#pragma once

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/Dialect.h"
#include "mlir/IR/DialectImplementation.h"
#include "mlir/IR/OpDefinition.h"
#include "mlir/Interfaces/ControlFlowInterfaces.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include <optional>

#include "ValueDistDialect.h.inc"
#define GET_TYPEDEF_CLASSES
#include "ValueDistTypes.h.inc"

#define GET_ATTRDEF_CLASSES
#include "ValueDistAttrs.h.inc"

#define GET_OP_CLASSES
#include "ValueDistOps.h.inc"

namespace spec_compiler {
namespace vdist {
bool isScalarType(mlir::Type t);
std::optional<RatAttr> makeReducedRat(mlir::MLIRContext *ctx, __int128 num, __int128 den);
} // namespace vdist

void registerVDistMem2Reg();
void registerVDistInstances();
void registerVDistRewrites();
} // namespace spec_compiler
