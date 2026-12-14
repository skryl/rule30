import Rule30.Quad.ReachLink

/-!
Check all 32768 possible input cones of height seven together. The
bit in lane k at output position p is the result of the kth ordinary
input, or of its single-site comparison when a test is requested.
-/
namespace Rule30.Quad.Reach.Cone
open Rule30.Plan.Packed

abbrev lanes := 32768
def words := strip lanes (fun k => variableMask k 15) 15

def Covers (x : Row) (j : Int) (k h w : Nat) :=
  ∀ p<2*h+1, bit lanes w p k = x (j-↑h+↑p)

def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => update lanes (evolve w t)

def toggle (w f : Nat) := w ^^^ (ones lanes <<< (lanes*f))

variable {x : Row} {j : Int} {k h t w s p : Nat}

theorem cover (x : Row) (j : Int) : ∃ k<lanes, Covers x j k 7 words := by
  let a : Nat → Bool := fun i => x (j-↑(7:Nat)+i)
  let k := pack a 15
  have small : k<lanes := pack_lt a 15
  refine ⟨k,small,?_⟩
  intro p hp
  have lt : p<15 := hp
  rw [words,strip_bit _ small lt,variable_bit (d:=15) small lt]
  simp [k,pack_bit,lt,a]

theorem Covers.after (a : Covers x j k h w) (t : Nat) (ht : t≤h) :
    Covers (run x t) j k (h-t) (evolve w t) := by
  induction t with
  | zero => simpa [evolve,run]
  | succ t ih =>
    intro p hp
    have z := ih (by omega)
    rw [evolve,update_bit,z _ (by omega),z _ (by omega),z _ (by omega)]
    rw [run,step]
    congr 2 <;> omega

private theorem mark (f p k : Nat) (lt : k<lanes) :
    (ones lanes <<< (lanes*f)).testBit (lanes*p+k) = decide (p=f) := by
  rw [Nat.testBit_shiftLeft,ones_bit]
  unfold lanes at *
  by_cases e : p=f
  · subst p
    simp [Nat.add_sub_cancel_left,lt]
  rw [decide_eq_false e,Bool.and_eq_false_iff]
  by_cases a : lanes*p+k<lanes*f
  · left
    exact decide_eq_false (Nat.not_le.mpr a)
  right
  unfold lanes at a
  exact decide_eq_false (by omega)

theorem Covers.toggled (a : Covers x j k h w) (lt : k<lanes) (p : Nat) :
    Covers (flip x (j+↑p)) j k h (toggle w (h+p)) := by
  intro i hi
  have z := a i hi
  unfold bit at z
  rw [bit,toggle,Nat.testBit_xor,z,mark _ _ _ lt,flip]
  by_cases e : i=h+p
  · rw [decide_eq_true e,if_pos (by omega),Bool.xor_true]
  rw [decide_eq_false e,if_neg (by omega),Bool.xor_false]

theorem Covers.center (a : Covers x j k h w) : bit lanes w h k=x j := by
  simpa using a h (by omega)

/-- At time s toggle offset p, reading the center of the cone at time t. -/
def test (s t p : Nat) :=
  let w := evolve words s
  let z := evolve (toggle w (7-s+p)) (t-s)
  ((z ^^^ evolve words t) >>> (lanes*(7-t))) &&& ones lanes

theorem active (a : Covers x j k 7 words) (lt : k<lanes)
    (past : s<t) (len : t≤s+3) (short : t≤7) (near : p≤1)
    (hit : (test s t p).testBit k=true) :
    Link x s (j+↑p) t j := by
  have e := ((a.after s (by omega)).toggled lt p).after (t-s) (by omega)
  rw [show 7-s-(t-s)=7-t by omega] at e
  have d := e.center
  have b := (a.after t short).center
  unfold bit at b d
  rw [test,Nat.testBit_and,ones_bit,decide_eq_true lt,Bool.and_true,
    Nat.testBit_shiftRight,Nat.testBit_xor,d,b] at hit
  refine ⟨past,len,by omega,?_⟩
  intro same
  rw [same,Bool.xor_self] at hit
  contradiction

end Rule30.Quad.Reach.Cone
