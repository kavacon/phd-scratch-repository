#pragma once

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/Dialect.h"
#include "mlir/IR/OpDefinition.h"
#include "mlir/Interfaces/ControlFlowInterfaces.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"

#include "ValueRegDialect.h.inc"
#define GET_OP_CLASSES
#include "ValueRegOps.h.inc"

namespace spec_compiler {
namespace vreg {
bool fitsSignedWidth(__int128 value, int64_t width);
} // namespace vreg

void registerVDistScalarize();
void registerVDistToVReg();
void registerVRegScheduleRelease();
void registerVRegAssignQubits();
} // namespace spec_compiler
