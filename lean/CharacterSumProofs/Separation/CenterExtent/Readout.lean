import CharacterSumProofs.Separation.ExtentCore
import CharacterSumProofs.Separation.Characters

namespace CharacterSumProofs.Separation
open Lean.Grind
namespace PauliReadout
variable {K : Type} [CommRing K] {X Y P : Type}

def pairing (xs : List X) (v : X → K) (A : X → X → K) :=
  sumL xs (fun i => v i*sumL xs (fun j => v j*A i j))

private theorem scaled (xs : List X) (v : X → K) (A : X → X → K) (c : K) :
    pairing xs v (fun i j => c*A i j)=c*pairing xs v A := by
  have e (i j) : v j*(c*A i j)=c*(v j*A i j) := by grind
  simp only [pairing,e,Sum.mul]
  rw [← Sum.mul]; apply Sum.congr; intro i; grind

private theorem linearSum (xs : List X) (v : X → K) (ls : List Y) (A : Y → X → X → K) :
    pairing xs v (fun i j => sumL ls (fun y => A y i j)) =
      sumL ls (fun y => pairing xs v (A y)) := by
  unfold pairing
  rw [Sum.swap ls xs]
  apply Sum.congr; intro i; simp only [Sum.mul]
  rw [← Sum.mul]; congr 1
  simp only [← Sum.mul]
  rw [Sum.swap xs ls]

private theorem outer (xs : List X) (v u : X → K) :
    pairing xs v (fun i j => u i*u j)=sumL xs (fun i => v i*u i)*sumL xs (fun i => v i*u i) := by
  have e (i j) : v j*(u i*u j)=u i*(v j*u j) := by grind
  simp only [pairing,e,Sum.mul]
  rw [← Sum.mul]; apply Sum.congr; intro i; grind


open scoped Classical in
/-- The Pauli expectation of a graph sign. Its derivative in translation
direction a has linear mask l. Character orthogonality removes every
modulation b except l. This evaluates the graph test in projection_energy. -/
theorem graph_pauli_test {n} (f : Bits n → Bool) (a b l : Bits n) (d : Bool)
    (derivative : ∀ x, (f x ^^ f (bx x a))=(d ^^ dot l x)) :
    pairing (cube n) (fun x => binarySign (f x))
      (fun x y => if y=bx x a then binarySign (dot b x) else 0) =
        if l=b then binarySign d*(2:Int)^n else 0 := by
  have pick (x : Bits n) : sumL (cube n) (fun y => binarySign (f y)*
        (if y=bx x a then binarySign (dot b x) else 0)) = binarySign (f (bx x a))*binarySign (dot b x) := by
    have e (y) : binarySign (f y)*(if y=bx x a then binarySign (dot b x) else 0) =
        if y=bx x a then binarySign (f y)*binarySign (dot b x) else 0 := by split <;> simp [*]
    simp only [e]; exact Sum.select _ _
  have term (x : Bits n) : binarySign (f x)*(binarySign (f (bx x a))*binarySign (dot b x)) =
      binarySign d*(binarySign (dot l x)*binarySign (dot b x)) := by
    rw [← Int.mul_assoc,← binarySign_xor,derivative,binarySign_xor,Int.mul_assoc]
  simp only [pairing,pick,term,Sum.mul,sign_orthogonal]; split <;> simp

/-- Project the leaves of a pure state with spectator coordinates y. The
density hypothesis is the Pauli expansion of its reduced Gram matrix. The
graph test evaluates each Pauli in the leaf graph state. Only common
unsigned labels survive. Both denominators are cleared. -/
theorem projection_energy (xs : List X) (ys : List Y) (labels : List P) (M : K)
    (v : Y → X → K) (graph : X → K) (pauli : P → X → X → K)
    (signs test : P → K)
    (density : ∀ i j, M*sumL ys (fun y => v y i*v y j) =
      sumL labels (fun a => signs a*pauli a i j))
    (graphTest : ∀ a, pairing xs graph (pauli a)=M*test a) :
    let projected := fun y => sumL xs (fun i => graph i*v y i)
    M*sumL ys (fun y => projected y*projected y)=M*sumL labels (fun a => signs a*test a) := by
  intro projected
  calc
    _ = M*sumL ys (fun y => pairing xs graph (fun i j => v y i*v y j)) := by simp only [outer,projected]
    _ = pairing xs graph (fun i j => M*sumL ys (fun y => v y i*v y j)) := by
      rw [scaled,linearSum xs graph ys (fun y i j => v y i*v y j)]
    _ = pairing xs graph (fun i j => sumL labels (fun a => signs a*pauli a i j)) := by simp only [density]
    _ = sumL labels (fun a => signs a*(M*test a)) := by
      rw [linearSum xs graph labels (fun a i j => signs a*pauli a i j)]
      simp only [scaled,graphTest]
    _ = _ := by rw [← Sum.mul]; apply Sum.congr; intro a; grind

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]
/-- Contract the projected spectator with any normalized realified vector. -/
theorem spectator_component (xs : List X) (ys : List Y) (labels : List P) (M : R) (pos : 0<M)
    (v : Y → X → R) (graph : X → R) (pauli : P → X → X → R)
    (signs test : P → R) (target : Y → R) (norm : sumL ys (fun y => target y*target y)=1)
    (density : ∀ i j, M*sumL ys (fun y => v y i*v y j)=sumL labels (fun a => signs a*pauli a i j))
    (graphTest : ∀ a, pairing xs graph (pauli a)=M*test a) :
    let projected := fun y => sumL xs (fun i => graph i*v y i)
    let amp := sumL ys (fun y => target y*projected y)
    amp*amp ≤ sumL labels (fun a => signs a*test a) := by
  intro projected amp
  have e := projection_energy xs ys labels M v graph pauli signs test density graphTest
  have h := dot_cauchy ys target projected; rw [norm,Semiring.one_mul] at h
  apply Classical.byContradiction; intro bad
  have t := OrderedRing.mul_lt_mul_of_pos_left (show sumL labels (fun a => signs a*test a)<amp*amp by grind) pos
  have j := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ M by grind)
  change M*sumL ys (fun y => projected y*projected y)=_ at e
  change amp*amp ≤ _ at h
  grind

end PauliReadout
end CharacterSumProofs.Separation
