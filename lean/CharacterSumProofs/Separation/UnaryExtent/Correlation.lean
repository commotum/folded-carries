import CharacterSumProofs.Separation.ExtentCore
import CharacterSumProofs.Separation.Characters

namespace CharacterSumProofs.Separation
open Lean.Grind

section Correlation
open scoped Classical

private theorem sum_square_shift {k} (f : Bits k → Int) :
    sumL (cube k) f * sumL (cube k) f =
      sumL (cube k) (fun a => sumL (cube k) (fun x => f x * f (bx x a))) := by
  rw [Sum.swap]
  have e (x : Bits k) : sumL (cube k) (fun a => f (bx x a)) = sumL (cube k) f := by
    have comm (a : Bits k) : bx x a=bx a x := funext fun i => Bool.xor_comm ..
    simp only [comm, cube_shift_sum]
  simp only [Sum.mul,e]
  rw [show (fun x => f x*sumL (cube k) f) = fun x => sumL (cube k) f*f x by funext; grind,Sum.mul]

def diff {n} (f : Bits n → Bool) (a x : Bits n) := f x ^^ f (bx x a)

/-- A nonradical row of the quadratic polar has a translation reversing its
character. The remaining rows each cost at most the ambient cardinality. -/
private theorem gauss_sum_sq {n} (f : Bits n → Bool) (rad : Bits n → Bool)
    (row : ∀ h, rad h=false → ∃ w, ∀ x, diff f h (bx x w) = !(diff f h x)) :
    let t := sumL (cube n) (fun x => binarySign (f x))
    t*t ≤ (2:Int)^n * sumL (cube n) (fun h => if rad h then 1 else 0) := by
  intro t
  rw [show t*t = _ from sum_square_shift (fun x => binarySign (f x)), ← Sum.mul]
  apply sum_mono
  intro h _
  change sumL (cube n) (fun x => binarySign (f x)*binarySign (f (bx x h))) ≤ _
  simp only [← binarySign_xor]
  change sumL (cube n) (fun x => binarySign (diff f h x)) ≤ _
  cases hr : rad h with
  | true =>
    have b := sum_mono (cube n) (fun x => binarySign (diff f h x)) (fun _ => (1:Int))
      (fun x _ => by cases diff f h x <;> decide)
    rw [Sum.const,cube_length,cast_two_pow] at b; simpa using b
  | false =>
    obtain ⟨w,hw⟩ := row h hr
    have q := cube_shift_sum w (fun x => binarySign (diff f h x))
    have flip (x : Bits n) : binarySign (diff f h (bx x w)) = -1*binarySign (diff f h x) := by
      rw [hw]; cases diff f h x <;> decide
    simp only [flip,Sum.mul] at q
    simp; omega

private theorem affine_gauss_bound {n k c} (embed : Bits k → Bits n) (V : Rows c n) (s : Bits c)
    (chart : ∀ F : Bits n → Int, sumL (cube k) (fun x => F (embed x)) =
      sumL (cube n) (fun x => if act V x=s then F x else 0))
    (f : Bits n → Bool) (rad : Bits n → Bool) (G : Int) (pos : 0 ≤ G)
    (rank : (2:Int)^n * sumL (cube n) (fun h => if rad h then 1 else 0) ≤ G*G)
    (row : ∀ h, rad h=false → ∃ w, ∀ x, diff f h (bx x w) = !(diff f h x)) :
    sumL (cube k) (fun x => binarySign (f (embed x))) ≤ G := by
  let ch (l : Bits c) (x : Bits n) := dot (act V x) l ^^ dot s l
  have derivative (l : Bits c) (h x : Bits n) :
      diff (ch l) h x = dot (act V h) l := by
    have lin : act V (bx x h)=bx (act V x) (act V h) := by
      funext i; change dot (V i) (bx x h) = _
      rw [dot_comm,dot_add]; simp only [bx,act,dot_comm (V i)]
    simp only [ch,diff,lin,dot_add]
    generalize dot (act V x) l=a; generalize dot (act V h) l=b; generalize dot s l=d
    cases a <;> cases b <;> cases d <;> rfl
  have walsh (l : Bits c) : sumL (cube n) (fun x => binarySign (f x ^^ ch l x)) ≤ G := by
    apply le_of_sq_le pos
    apply Int.le_trans (gauss_sum_sq _ rad ?_) rank
    intro h hh; obtain ⟨w,hw⟩ := row h hh
    have split (x : Bits n) : diff (fun z => f z ^^ ch l z) h x =
        (diff f h x ^^ dot (act V h) l) := by
      rw [← derivative l h x]
      simp only [diff,Bool.xor_assoc,Bool.xor_left_comm]
    refine ⟨w,fun x => ?_⟩
    rw [split,split,hw]; cases diff f h x <;> cases dot (act V h) l <;> rfl
  have all := sum_mono (cube c) (fun l => sumL (cube n) (fun x => binarySign (f x ^^ ch l x)))
    (fun _ => G) (fun l _ => walsh l)
  rw [Sum.swap,Sum.const,cube_length,cast_two_pow] at all
  have isolate (x : Bits n) : sumL (cube c) (fun l => binarySign (f x ^^ ch l x)) =
      2^c*(if act V x=s then binarySign (f x) else 0) := by
    simp only [ch,binarySign_xor,Sum.mul,sign_orthogonal]
    split <;> grind
  simp only [isolate,Sum.mul] at all
  rw [chart (fun x => binarySign (f x))]; exact Int.le_of_mul_le_mul_left all (Int.pow_pos (by decide))

/-- Affine coordinates for a k-dimensional support cut out by Vx=s. The
rank hypothesis counts the radical of each full-space derivative polar.
For odd n≥5 take G=2^((n+5)/2). Dividing by 2^(n+k) gives the fidelity. -/
theorem unary_cubic_fidelity_bound {n k c} (f : Bits n → Bool) (embed dir : Bits k → Bits n)
    (V : Rows c n) (s : Bits c)
    (chart : ∀ F : Bits n → Int, sumL (cube k) (fun x => F (embed x)) =
      sumL (cube n) (fun x => if act V x=s then F x else 0))
    (shift : ∀ x a, embed (bx x a)=bx (embed x) (dir a))
    (rad : Bits k → Bits n → Bool) (G : Int) (pos : 0 ≤ G)
    (rank : ∀ a, a≠zeroBits k → (2:Int)^n * sumL (cube n) (fun h => if rad a h then 1 else 0) ≤ G*G)
    (polar : ∀ a, a≠zeroBits k → ∀ h, rad a h=false → ∃ w, ∀ x,
      diff (diff f (dir a)) h (bx x w) = !(diff (diff f (dir a)) h x)) :
    let T := sumL (cube k) (fun x => binarySign (f (embed x)))
    T*T ≤ (2:Int)^k*(1+G) := by
  classical
  intro T
  rw [show T*T = _ from sum_square_shift (fun x => binarySign (f (embed x)))]
  have b := sum_mono (cube k)
    (fun a => sumL (cube k) (fun x => binarySign (f (embed x))*binarySign (f (embed (bx x a)))))
    (fun a => (if a=zeroBits k then (2:Int)^k else 0)+G) (by
      intro a _
      by_cases z : a=zeroBits k
      · rw [if_pos z]
        have m := sum_mono (cube k) _ (fun _ => (1:Int)) (fun x _ =>
          show binarySign (f (embed x))*binarySign (f (embed (bx x a))) ≤ 1 by
            cases f (embed x) <;> cases f (embed (bx x a)) <;> decide)
        rw [Sum.const,cube_length,cast_two_pow] at m; omega
      · rw [if_neg z,Int.zero_add]
        simp only [shift,← binarySign_xor]
        exact affine_gauss_bound embed V s chart (diff f (dir a)) (rad a) G pos (rank a z) (polar a z))
  rw [Sum.add,Sum.select (zeroBits k) (fun _ => (2:Int)^k),Sum.const,cube_length,cast_two_pow] at b
  grind

theorem unary_odd_rank_scale (m : Nat) :
    (2:Int)^(2*m+5)*32 = (2^(m+5):Int)*(2^(m+5):Int) ∧
    (2:Int)^(m+5)*2^m=2^(2*m+5) := by
  rw [← Int.pow_add,← Int.pow_add]
  have e : m+5+(m+5)=(2*m+5)+5 := by omega
  rw [e,Int.pow_add (2:Int) (2*m+5) 5,show m+5+m=2*m+5 by omega]
  exact ⟨rfl,rfl⟩

end Correlation
end CharacterSumProofs.Separation
