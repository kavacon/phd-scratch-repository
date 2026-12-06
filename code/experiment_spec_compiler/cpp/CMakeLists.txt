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

add_llvm_executable(spec-compiler-opt
  spec-compiler-opt.cpp
  ValueDist.cpp
  Instances.cpp
  Rewrites.cpp
)
set_target_properties(spec-compiler-opt PROPERTIES
  RUNTIME_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}"
)
add_dependencies(spec-compiler-opt ValueDistIncGen)

get_property(dialect_libs GLOBAL PROPERTY MLIR_DIALECT_LIBS)
get_property(conversion_libs GLOBAL PROPERTY MLIR_CONVERSION_LIBS)
target_link_libraries(spec-compiler-opt PRIVATE
  ${dialect_libs}
  ${conversion_libs}
  MLIRFuncInlinerExtension
  MLIRFuncTransforms
  MLIRFuncDialect
  MLIRMemRefDialect
  MLIRIR
  MLIRParser
  MLIRPass
  MLIRTransforms
  MLIROptLib
  MLIRAnalysis
)
