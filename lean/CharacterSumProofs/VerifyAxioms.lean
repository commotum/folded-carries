import CharacterSumProofs
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Inspect the actual transitive kernel dependencies, including private
proofs and definitions in every imported project module. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut counts : NameMap Nat := {}
  let mut used : NameSet := {}
  let mut total : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CharacterSumProofs).isPrefixOf mod do continue
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "{name} depends on {dep}"
      used := used.insert dep
    counts := counts.insert mod (counts.getD mod 0 + 1)
    total := total + 1
  let expected := #[
    `CharacterSumProofs.Finite,
    `CharacterSumProofs.Bridge,
    `CharacterSumProofs.Coordinates,
    `CharacterSumProofs.CyclicCarry,
    `CharacterSumProofs.Cyclotomic,
    `CharacterSumProofs.KasamiAndField,
    `CharacterSumProofs.ParityCodes,
    `CharacterSumProofs.Boundaries,
    `CharacterSumProofs.Moments,
    `CharacterSumProofs.Concentration,
    `CharacterSumProofs.Separation.Characters,
    `CharacterSumProofs.Separation.ExtentCore,
    `CharacterSumProofs.Separation.CenterExtent,
    `CharacterSumProofs.Separation.CenterExtent.CCZ,
    `CharacterSumProofs.Separation.CenterExtent.Pauli,
    `CharacterSumProofs.Separation.CenterExtent.Readout,
    `CharacterSumProofs.Separation.CenterExtent.Slices,
    `CharacterSumProofs.Separation.UnaryExtent,
    `CharacterSumProofs.Separation.UnaryExtent.Alternating,
    `CharacterSumProofs.Separation.UnaryExtent.Correlation,
    `CharacterSumProofs.Separation.UnaryExtent.Polar,
    `CharacterSumProofs.Separation.UnaryExtent.Skew,
    `CharacterSumProofs.Separation.GaussianRank,
    `CharacterSumProofs.Separation.ParityControls,
    `CharacterSumProofs.Separation.FoldedAndPerturb,
    `CharacterSumProofs.Separation.RigidityAndUnification,
    `CharacterSumProofs.MultiStrandCarry,
    `CharacterSumProofs.FoldedLabels,
    `CharacterSumProofs.DividedPowers,
    `CharacterSumProofs.SignRecovery,
    `CharacterSumProofs.AdicSignRecovery,
    `CharacterSumProofs.PermutationCoprimality,
    `CharacterSumProofs.WelchPotential,
    `CharacterSumProofs.FrobeniusDoubling,
    `CharacterSumProofs.TeichmullerLift,
    `CharacterSumProofs.GaussianSubgroup,
    `CharacterSumProofs.GaussianPeriods,
    `CharacterSumProofs.CenteredNTT,
    `CharacterSumProofs.Gen4Primes
  ]
  for mod in expected do
    unless counts.contains mod do throwError "Missing library module {mod}"
  for (mod, n) in counts.toList do logInfo m!"{mod} — {n} declarations checked"
  logInfo m!"Total imported library declarations: {total} across {counts.size} modules"
  logInfo m!"Kernel dependencies {used.toList}"
