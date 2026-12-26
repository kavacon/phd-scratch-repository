"""Tests for the interactive supervisor walkthrough demo UI."""

from __future__ import annotations

import json
import unittest

from experiment_spec_compiler.demos import build_demo


def _iter_blocks(blocks):
    for block in blocks:
        yield block
        btype = block.get("type")
        if btype == "switcher":
            for option in block.get("options", ()):
                yield from _iter_blocks(option.get("blocks", ()))
        elif btype == "columns":
            for child in block.get("children", ()):
                yield from _iter_blocks(child)
        elif btype == "timeline":
            yield from _iter_blocks(block.get("panes", ()))
            for frame in block.get("frames", ()):
                yield from _iter_blocks(frame.get("blocks", ()))


def _metric_cards_by_label(stage_dict: dict) -> dict[str, dict]:
    cards: dict[str, dict] = {}
    for block in _iter_blocks(stage_dict.get("blocks", ())):
        if block.get("type") == "metrics":
            for card in block.get("cards", ()):
                cards[card["label"]] = card
    return cards


def _find_blocks(stage_dict: dict, block_type: str) -> list[dict]:
    return [b for b in _iter_blocks(stage_dict.get("blocks", ())) if b.get("type") == block_type]


class DemoWalkthroughTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.demo = build_demo()

    def test_bootstrap_declares_inputs_cases_steps_and_actions(self) -> None:
        boot = self.demo.bootstrap()
        self.assertEqual(
            [inp["id"] for inp in boot["inputs"]],
            ["source", "release_strategy", "qubit_budget"],
        )
        self.assertEqual(
            [case["id"] for case in boot["cases"]],
            [
                "shared_correlation",
                "independent_reprep",
                "temp_chain_release",
                "algebraic_cse",
                "signed_subtraction",
            ],
        )
        self.assertEqual(
            [step["id"] for step in boot["steps"]],
            ["rewrites", "schedule_release", "optimize_circuit"],
        )
        self.assertEqual(
            set(boot["urls"]["actions"].keys()),
            {"tamper_indep", "tamper_release", "tamper_width", "tamper_gate"},
        )
        # Ensure bootstrap is cleanly JSON-serializable.
        json.dumps(boot)

    def test_all_curated_presets_certify_across_all_stages(self) -> None:
        for case in self.demo.cases:
            with self.subTest(case=case.id):
                resp = self.demo.run_request({"inputs": {"case": case.id}})
                json.dumps(resp)
                self.assertIsNone(resp.get("error"), f"{case.id} returned error: {resp.get('error')}")
                stages = resp["stages"]
                self.assertEqual(len(stages), 4)
                for stage in stages:
                    self.assertFalse(stage["failed"], f"{case.id} stage {stage['id']} failed")

                s2_cards = _metric_cards_by_label(stages[1])
                self.assertEqual(s2_cards["spec-validator --certify"]["value"], "CERTIFIED")

                s3_cards = _metric_cards_by_label(stages[2])
                self.assertEqual(s3_cards["spec-validator --certify-reg"]["value"], "CERTIFIED")
                self.assertTrue(_find_blocks(stages[2], "grid"))
                self.assertTrue(_find_blocks(stages[2], "stats"))

                s4_cards = _metric_cards_by_label(stages[3])
                self.assertEqual(s4_cards["spec-validator --certify-circuit"]["value"], "CERTIFIED")
                self.assertEqual(s4_cards["PyZXQiskitBackend equiv"]["value"], "EQUIVALENT")
                self.assertIn("trusted_in_coq=False", s4_cards["PyZXQiskitBackend equiv"]["sub"])

                # Switcher provides both OpenQASM 2.0 and Qiskit ASCII diagram.
                switchers = _find_blocks(stages[3], "switcher")
                self.assertEqual(len(switchers), 1)
                option_ids = [o["id"] for o in switchers[0]["options"]]
                self.assertIn("qasm", option_ids)
                self.assertIn("ascii_c0", option_ids)

                # Born-rule distribution table present.
                stats_blocks = _find_blocks(stages[3], "stats")
                self.assertEqual(len(stats_blocks), 1)

                if case.id == "temp_chain_release":
                    self.assertGreater(int(s3_cards["vreg.release events"]["value"]), 0)
                    grid = _find_blocks(stages[2], "grid")[0]
                    marks = {cell["mark"] for row in grid["rows"] for cell in row["cells"]}
                    self.assertIn("R", marks)
                    self.assertIn("*", marks)

                if case.id == "signed_subtraction":
                    dist_labels = [row["label"] for row in stats_blocks[0]["rows"]]
                    self.assertIn("-3", dist_labels)
                    self.assertIn("-2", dist_labels)
                    self.assertIn("-1", dist_labels)
                    self.assertIn("0", dist_labels)
                    self.assertIn("1", dist_labels)

    def test_toggleable_steps_rewrites_release_and_optimize_circuit(self) -> None:
        # 1. rewrites off vs on on algebraic_cse.
        res_no_rw = self.demo.run_request(
            {"inputs": {"case": "algebraic_cse"}, "steps": ["schedule_release"]}
        )
        res_rw = self.demo.run_request(
            {"inputs": {"case": "algebraic_cse"}, "steps": ["rewrites", "schedule_release"]}
        )
        self.assertIsNone(res_no_rw.get("error"))
        self.assertIsNone(res_rw.get("error"))
        s2_no_rw = _metric_cards_by_label(res_no_rw["stages"][1])
        s2_rw = _metric_cards_by_label(res_rw["stages"][1])
        self.assertEqual(s2_no_rw["--vdist-rewrites"]["value"], "OFF")
        self.assertEqual(s2_rw["--vdist-rewrites"]["value"], "ON")
        self.assertEqual(s2_no_rw["spec-validator --certify"]["value"], "CERTIFIED")
        self.assertEqual(s2_rw["spec-validator --certify"]["value"], "CERTIFIED")
        post_no_rw = int(s2_no_rw["vdist ops"]["value"].split("→")[1].strip())
        post_rw = int(s2_rw["vdist ops"]["value"].split("→")[1].strip())
        self.assertLess(post_rw, post_no_rw)

        # 2. optimize_circuit off vs on on shared_correlation.
        res_no_opt = self.demo.run_request(
            {"inputs": {"case": "shared_correlation"}, "steps": ["rewrites", "schedule_release"]}
        )
        res_opt = self.demo.run_request(
            {
                "inputs": {"case": "shared_correlation"},
                "steps": ["rewrites", "schedule_release", "optimize_circuit"],
            }
        )
        c4_no_opt = _metric_cards_by_label(res_no_opt["stages"][3])
        c4_opt = _metric_cards_by_label(res_opt["stages"][3])
        self.assertEqual(c4_no_opt["PyZXQiskitBackend equiv"]["value"], "OFF")
        self.assertEqual(c4_opt["PyZXQiskitBackend equiv"]["value"], "EQUIVALENT")
        self.assertFalse(_find_blocks(res_no_opt["stages"][3], "diff"))
        self.assertTrue(_find_blocks(res_opt["stages"][3], "diff"))

        # 3. schedule_release off vs on on temp_chain_release.
        res_no_rel = self.demo.run_request(
            {"inputs": {"case": "temp_chain_release"}, "steps": ["rewrites"]}
        )
        res_rel = self.demo.run_request(
            {"inputs": {"case": "temp_chain_release"}, "steps": ["rewrites", "schedule_release"]}
        )
        s3_no_rel = _metric_cards_by_label(res_no_rel["stages"][2])
        s3_rel = _metric_cards_by_label(res_rel["stages"][2])
        self.assertEqual(int(s3_no_rel["vreg.release events"]["value"]), 0)
        self.assertGreater(int(s3_rel["vreg.release events"]["value"]), 0)
        self.assertLess(
            int(s3_rel["Physical qubit pool"]["value"]),
            int(s3_no_rel["Physical qubit pool"]["value"]),
        )

    def test_all_four_adversarial_actions_return_rejected(self) -> None:
        # 1. tamper_indep on independent_reprep (collapses distinct draws) and shared_correlation.
        for case_id in ("independent_reprep", "shared_correlation"):
            resp = self.demo.action_request(
                "tamper_indep", {"inputs": {"case": case_id}, "steps": ["rewrites"]}
            )
            cards = {
                c["label"]: c
                for b in _iter_blocks(resp["blocks"])
                if b.get("type") == "metrics"
                for c in b["cards"]
            }
            self.assertEqual(cards["Baseline MLIR_post"]["value"], "CERTIFIED")
            self.assertEqual(cards["Tampered MLIR_post"]["value"], "REJECTED")
            self.assertTrue(any("REJECTED" in b.get("text", "") for b in resp["blocks"] if b["type"] == "note"))

        # 2. tamper_release
        resp_rel = self.demo.action_request(
            "tamper_release",
            {"inputs": {"case": "temp_chain_release"}, "steps": ["rewrites", "schedule_release"]},
        )
        cards_rel = {
            c["label"]: c
            for b in _iter_blocks(resp_rel["blocks"])
            if b.get("type") == "metrics"
            for c in b["cards"]
        }
        self.assertEqual(cards_rel["Baseline MLIR_reg"]["value"], "CERTIFIED")
        self.assertEqual(cards_rel["Tampered MLIR_reg"]["value"], "REJECTED")

        # 3. tamper_width
        resp_w = self.demo.action_request(
            "tamper_width",
            {"inputs": {"case": "shared_correlation"}, "steps": ["rewrites", "schedule_release"]},
        )
        cards_w = {
            c["label"]: c
            for b in _iter_blocks(resp_w["blocks"])
            if b.get("type") == "metrics"
            for c in b["cards"]
        }
        self.assertEqual(cards_w["Baseline MLIR_reg"]["value"], "CERTIFIED")
        self.assertEqual(cards_w["Tampered MLIR_reg"]["value"], "REJECTED")

        # 4. tamper_gate (rejected by BOTH spec-validator and PyZXQiskitBackend)
        resp_g = self.demo.action_request(
            "tamper_gate",
            {"inputs": {"case": "signed_subtraction"}, "steps": ["rewrites", "schedule_release"]},
        )
        cards_g = {
            c["label"]: c
            for b in _iter_blocks(resp_g["blocks"])
            if b.get("type") == "metrics"
            for c in b["cards"]
        }
        self.assertEqual(cards_g["Baseline Circuit_0"]["value"], "CERTIFIED")
        self.assertEqual(cards_g["Tampered Circuit_0"]["value"], "REJECTED")
        self.assertEqual(cards_g["PyZXQiskitBackend"]["value"], "MISMATCH")

    def test_non_power_of_two_keeps_stages_1_to_3_certified(self) -> None:
        resp = self.demo.run_request(
            {
                "inputs": {
                    "source": "a = 0..3; return a;",
                    "release_strategy": "eager",
                    "qubit_budget": 0,
                },
                "steps": ["rewrites", "schedule_release", "optimize_circuit"],
            }
        )
        self.assertIsNone(resp.get("error"))
        self.assertFalse(resp["stages"][0]["failed"])
        self.assertFalse(resp["stages"][1]["failed"])
        self.assertFalse(resp["stages"][2]["failed"])
        self.assertTrue(resp["stages"][3]["failed"])


if __name__ == "__main__":
    unittest.main()
