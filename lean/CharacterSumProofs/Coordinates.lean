import Init

namespace CharacterSumProofs
open Lean.Grind

def coordSum {K} [CommRing K] : {r : Nat} → (Fin r → K) → K
  | 0, _ => 0
  | r+1, f => f 0 + @coordSum K _ r (fun i => f i.succ)

end CharacterSumProofs
