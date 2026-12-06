import CharacterSumProofs
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Inspect the actual transitive kernel dependencies, including private
proofs and definitions in each imported project module. -/
namespace CharacterSumProofs.Verification
open CharacterSumProofs.Separation

/-- On one output, two identity branches with opposite normalized weights cancel. -/
theorem cancelling_branches :
    let b : Bool → Rat × Rat := fun j => if j then (-1/2,-1/2) else (1/2,1/2)
    let a : Bool → Rat × Rat := fun _ => (1,0)
    sumL [false,true] (fun j => normSq (b j))=1 ∧
    (∀ j, normSq (a j)=1) ∧ normSq (coherent [false,true] b a)=0 := by
  dsimp [sumL,normSq,coherent,cmul]
  constructor <;> grind

#print axioms cancelling_branches
end CharacterSumProofs.Verification

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut counts : NameMap Nat := {}
  let mut used : NameSet := {}
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CharacterSumProofs).isPrefixOf mod do continue
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "{name} depends on {dep}"
      used := used.insert dep
    counts := counts.insert mod (counts.getD mod 0 + 1)
  for mod in #[`CharacterSumProofs.Separation.ExtentCore, `CharacterSumProofs.Separation.CenterExtent,
      `CharacterSumProofs.Separation.UnaryExtent, `CharacterSumProofs.Separation.GaussianRank,
      `CharacterSumProofs.Separation.ParityControls, `CharacterSumProofs.Separation.FoldedAndPerturb,
      `CharacterSumProofs.Separation.RigidityAndUnification] do
    unless counts.contains mod do throwError "Missing Stage 2 module {mod}"
  for (mod, n) in counts.toList do logInfo m!"{mod} — {n} declarations checked"
  logInfo m!"Kernel dependencies {used.toList}"
