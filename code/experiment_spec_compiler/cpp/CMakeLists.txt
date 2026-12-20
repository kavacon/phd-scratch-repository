cmake_minimum_required(VERSION 3.20)
project(experiment_spec_compiler LANGUAGES C CXX)

find_package(MLIR REQUIRED CONFIG)
list(APPEND CMAKE_MODULE_PATH "${MLIR_CMAKE_DIR}" "${LLVM_CMAKE_DIR}")
include(TableGen)
include(AddLLVM)
include(AddMLIR)
include(HandleLLVMOptions)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

include_directories(
  ${LLVM_INCLUDE_DIRS}
  ${MLIR_INCLUDE_DIRS}
  ${CMAKE_CURRENT_SOURCE_DIR}
  ${CMAKE_CURRENT_BINARY_DIR}
)
add_definitions(${LLVM_DEFINITIONS})

set(LLVM_TARGET_DEFINITIONS ValueDist.td)
mlir_tablegen(ValueDistDialect.h.inc -gen-dialect-decls -dialect=vdist)
mlir_tablegen(ValueDistDialect.cpp.inc -gen-dialect-defs -dialect=vdist)
mlir_tablegen(ValueDistTypes.h.inc -gen-typedef-decls -typedefs-dialect=vdist)
mlir_tablegen(ValueDistTypes.cpp.inc -gen-typedef-defs -typedefs-dialect=vdist)
mlir_tablegen(ValueDistAttrs.h.inc -gen-attrdef-decls -attrdefs-dialect=vdist)
mlir_tablegen(ValueDistAttrs.cpp.inc -gen-attrdef-defs -attrdefs-dialect=vdist)
mlir_tablegen(ValueDistOps.h.inc -gen-op-decls -dialect=vdist)
mlir_tablegen(ValueDistOps.cpp.inc -gen-op-defs -dialect=vdist)
add_public_tablegen_target(ValueDistIncGen)

set(LLVM_TARGET_DEFINITIONS ValueReg.td)
mlir_tablegen(ValueRegDialect.h.inc -gen-dialect-decls -dialect=vreg)
mlir_tablegen(ValueRegDialect.cpp.inc -gen-dialect-defs -dialect=vreg)
mlir_tablegen(ValueRegOps.h.inc -gen-op-decls -dialect=vreg)
mlir_tablegen(ValueRegOps.cpp.inc -gen-op-defs -dialect=vreg)
add_public_tablegen_target(ValueRegIncGen)

add_llvm_executable(spec-compiler-opt
  spec-compiler-opt.cpp
  ValueDist.cpp
  Mem2Reg.cpp
  Instances.cpp
  Rewrites.cpp
  ValueReg.cpp
  Scalarize.cpp
  LowerToReg.cpp
  ScheduleRelease.cpp
  AssignQubits.cpp
)
set_target_properties(spec-compiler-opt PROPERTIES
  RUNTIME_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}"
)
add_dependencies(spec-compiler-opt ValueDistIncGen ValueRegIncGen)

target_link_libraries(spec-compiler-opt PRIVATE
  MLIRFuncDialect
  MLIRMemRefDialect
  MLIRIR
  MLIRParser
  MLIRPass
  MLIRTransforms
  MLIROptLib
  MLIRAnalysis
)
