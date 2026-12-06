#include "Dialects.h"
#include "mlir/Dialect/Func/Extensions/InlinerExtension.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/Func/Transforms/Passes.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/MemRef/Transforms/Passes.h"
#include "mlir/InitAllDialects.h"
#include "mlir/Transforms/Passes.h"
#include "mlir/Tools/mlir-opt/MlirOptMain.h"

int main(int argc, char **argv) {
  mlir::registerCSE();
  mlir::registerCanonicalizer();
  mlir::registerSCCP();
  mlir::registerInliner();
  mlir::registerSymbolDCE();
  mlir::registerLoopInvariantCodeMotion();
  mlir::registerControlFlowSink();
  mlir::registerRemoveDeadValues();
  mlir::registerSROA();
  mlir::registerTopologicalSort();
  mlir::memref::registerMemRefPasses();
  mlir::func::registerFuncPasses();
  spec_compiler::registerVDistMem2Reg();
  spec_compiler::registerVDistInstances();
  spec_compiler::registerVDistRewrites();

  mlir::DialectRegistry registry;
  mlir::registerAllDialects(registry);
  mlir::func::registerInlinerExtension(registry);
  registry.insert<spec_compiler::vdist::VDistDialect>();

  return mlir::asMainReturnCode(mlir::MlirOptMain(argc, argv, "spec-compiler-opt\n", registry));
}
