#include "ValueDist.h"
#include "ValueReg.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Tools/mlir-opt/MlirOptMain.h"
#include "mlir/Transforms/Passes.h"

int main(int argc, char **argv) {
  mlir::registerCSE();
  mlir::registerCanonicalizer();
  mlir::registerSCCP();
  spec_compiler::registerVDistMem2Reg();
  spec_compiler::registerVDistInstances();
  spec_compiler::registerVDistRewrites();
  spec_compiler::registerVDistScalarize();
  spec_compiler::registerVDistToVReg();
  spec_compiler::registerVRegScheduleRelease();
  spec_compiler::registerVRegAssignQubits();

  mlir::DialectRegistry registry;
  registry.insert<mlir::func::FuncDialect, mlir::memref::MemRefDialect,
                  spec_compiler::vdist::VDistDialect, spec_compiler::vreg::VRegDialect>();

  return mlir::asMainReturnCode(mlir::MlirOptMain(argc, argv, "spec-compiler-opt\n", registry));
}
