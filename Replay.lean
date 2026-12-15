import Lean
import Lean.Replay

open Lean

def libraries : Array Import := #[
  { module := `Mathlib.Analysis.Complex.CauchyIntegral },
  { module := `Mathlib.Analysis.Fourier.AddCircleMulti },
  { module := `Mathlib.Analysis.InnerProductSpace.Dual },
  { module := `Mathlib.Analysis.InnerProductSpace.Orthonormal },
  { module := `Mathlib.Analysis.Normed.Operator.BanachSteinhaus },
  { module := `Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv },
  { module := `Mathlib.Analysis.SpecialFunctions.Exp },
  { module := `Mathlib.MeasureTheory.Function.L2Space },
  { module := `Mathlib.Tactic.FieldSimp },
  { module := `Mathlib.Tactic.Linarith },
  { module := `Mathlib.Tactic.Positivity },
  { module := `Mathlib.Topology.Baire.CompleteMetrizable },
  { module := `Mathlib.Topology.Baire.Lemmas }
]

def roots : List Name :=
  [`V34.main_embedding,
   `Bidisc.Merged.nehari_projection,
   `Bidisc.Merged.hankel_not_bmo,
   `V34.weak_factorization,
   `V34.dyadic_family,
   `Bidisc.Merged.strip_limsup,
   `Bidisc.Merged.boundary_square,
   `Quilt.selected_pack,
   `Quilt.selected_union,
   `Bidisc.Sampling.tree_estimate,
   `Review.theorem_one,
   `Bidisc.Merged.nehari_strong,
   `Bidisc.Merged.product_bmo_obstruction]

/-- Replay the entire project dependency graph of the stated results. Only the
original Mathlib environment is assumed. Compiler artifacts outside the graph
play no role. Reject any new axiom, unsafe definition or proof placeholder. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules libraries {}
  let full ← importModules #[{module := `V34}] {}
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    unless base.contains n || fresh.contains n do
      let some ci := full.find? n | throw <| IO.userError s!"Missing constant {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unverified declaration {n}"
      if ci.type.hasSorry || ((ci.value? true).any fun e => e.hasSorry) then
        throw <| IO.userError s!"Placeholder in {n}"
      fresh := fresh.insert n ci
      for c in ci.getUsedConstantsAsSet do
        pending := c :: pending
      if let .inductInfo info := ci then
        pending := info.ctors ++ info.all ++ pending
  IO.println s!"Replaying {fresh.size} declarations in the imported Mathlib environment."
  let checked ← base.replay fresh
  for n in roots do
    unless fresh.contains n && checked.contains n do
      throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Kernel accepted {n}"
  IO.println "Replay completed."
