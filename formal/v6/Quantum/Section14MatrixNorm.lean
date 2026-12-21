import Mathlib.Analysis.Matrix.Normed

/-! A local, consistent Banach-algebra topology for the §14 square
matrix Fréchet derivatives. All underlying matrix operations are
unchanged, and no instance is opened outside §14. -/
noncomputable section
open scoped Matrix.Norms.Operator
namespace SAQG.Quantum.Section14MatrixNorm

scoped instance (priority := 2000) matrixTopology {n A : Type*} [Fintype n]
    [NormedAddCommGroup A] : TopologicalSpace (Matrix n n A) :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup (Matrix n n A)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

scoped instance (priority := 2000) matrixAddGroup {n A : Type*} [Fintype n]
    [NormedAddCommGroup A] : AddCommGroup (Matrix n n A) :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup (Matrix n n A)).toAddCommGroup

scoped instance (priority := 2000) matrixModule {K n A : Type*} [NormedField K] [Fintype n]
    [NormedAddCommGroup A] [NormedSpace K A] : Module K (Matrix n n A) :=
  (Matrix.linftyOpNormedSpace : NormedSpace K (Matrix n n A)).toModule

end SAQG.Quantum.Section14MatrixNorm
