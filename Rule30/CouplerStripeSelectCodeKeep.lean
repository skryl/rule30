import Rule30.CouplerStripeSelectCodeRun

/-! For the slower layout a later stage lasts a multiple of
the entire return period of everything already written. The word
restored at the next handoff contains the updated values. -/
namespace Rule30.WriteChain.Select.Code
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)

def power (d : Nat) := 2^(2*d+2)

def tag (d : Nat) := power d-1

def buildList : Nat → List Record → List Entry
  | _,[] => []
  | d,a::xs => (tag d,a)::buildList (d+delay (tag d)) xs

theorem count (d : Nat) : delay (tag d)=64*power d := by
  have h : 0<power d := Nat.two_pow_pos _
  rw [delay,tag,Nat.sub_add_cancel h]

theorem concat (d : Nat) (xs ys : List Record) :
    buildList d (xs++ys)=buildList d xs ++ buildList (d+elapsed (buildList d xs)) ys := by
  induction xs generalizing d with
  | nil => simp [buildList,elapsed]
  | cons r xs ih =>
    rw [List.cons_append,buildList,buildList,elapsed,List.cons_append,ih,Nat.add_assoc]

theorem divides (a d : Nat) (l : a≤d) (xs : List Record) :
    power a ∣ elapsed (buildList d xs) := by
  induction xs generalizing d with
  | nil => exact ⟨0,by simp [buildList,elapsed]⟩
  | cons r xs ih =>
    rw [buildList,elapsed]
    apply Nat.dvd_add
    · rw [count]
      exact Nat.dvd_trans (show power a ∣ power d from Nat.pow_dvd_pow _ (by omega))
        (Nat.dvd_mul_left _ _)
    exact ih _ (by omega)

theorem suffix (xs ys : List Entry) (b : Bool) :
    Cycle (seed (xs++ys) b) (size ys) (power (elapsed xs)) := by
  have k : Shared (size (xs++ys)+2) (seed (xs++ys) b) blanks := by
    intro j l
    exact finite _ _ _ (.inr (by omega))
  have h := extendBlank k (2*elapsed xs+2)
  rw [show size (xs++ys)+2-↑(2*elapsed xs+2:Nat)=size ys by
    unfold size;rw [append];omega] at h
  exact h

theorem keep (xs ys zs : List Entry) (b : Bool) (h : power (elapsed xs) ∣ elapsed ys) :
    let x := seed (xs++(ys++zs)) b
    Shared (size (ys++zs)) (right x (elapsed xs+elapsed ys)) (right x (elapsed xs)) := by
  dsimp only
  obtain ⟨k,e⟩ := h
  rw [Nat.add_comm,e]
  exact ((suffix xs (ys++zs) b).times k).later _

end Rule30.WriteChain.Select.Code
