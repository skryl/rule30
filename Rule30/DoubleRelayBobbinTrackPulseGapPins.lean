import Rule30.DoubleRelayBobbinTrackPulseGapProgram

/-! Packed finite cones for the three earliest distinguished questions.
The control clock is independent of every replacement. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Carrier
open Plan Packet Rule30.Plan.Packed
set_option Elab.async false

def incoming (n v : Nat) := update 1 (join 1 1 (controls.testBit n).toNat v)
def put (v : Nat) (b : Bool) := if v.testBit 2=b then v else v ^^^ 4
def issued (v n : Nat) (b c : Bool) :=
  if n=20 then put v b else if n=57 then put v c else v

def coil (a b c : Bool) : Nat → Nat
  | 0 => initial a
  | i+1 => issued (incoming i (coil a b c i)) (i+1) b c

variable {x : Row} {v n : Nat}

theorem written (h : Has x 1 n v) (b : Bool) : Has (write x b) 1 n (put v b) := by
  intro i l
  have z : (4:Nat).testBit i=decide (i=2) := by
    rw [show (4:Nat)=2^2 by rfl,Nat.testBit_two_pow]
    simp [eq_comm]
  by_cases d : i=2
  · subst i
    rw [show 1+↑(2:Nat)=(3:Int) by decide,write,if_pos rfl,put]
    split
    · assumption
    · rename_i e
      rw [Nat.testBit_xor,z]
      cases a : v.testBit 2 <;> cases b <;> simp_all
  · rw [write,if_neg (by omega),put]
    split
    · exact h i l
    · rw [Nat.testBit_xor,z,decide_eq_false d]
      simpa using h i l

theorem applied (h : Has x 1 n v) (t : Nat) (b c : Bool) :
    Has (setAt b c t x) 1 n (issued v t b c) := by
  unfold setAt issued
  split
  · exact written h b
  split
  · exact written h c
  exact h

theorem tick {t : Nat} (g : Has x 1 n v) (e : x 0=controls.testBit t) :
    Has (step x) 1 (n-1) (incoming t v) := by
  by_cases a : n=0
  · intro i l
    omega
  have z : Has x 0 1 (controls.testBit t).toNat := by
    intro i l
    rw [show i=0 by omega,Int.natCast_zero,Int.zero_add,e]
    cases controls.testBit t <;> rfl
  exact (z.append g).after 1 (by omega)

def trace (a b c : Bool) (east : Row) := branch (row a east) b c

theorem known (a b c : Bool) (east : Row) (t : Nat) (l : t≤121) :
    Has (trace a b c east t) 1 (121-t) (coil a b c t) := by
  induction t with
  | zero => exact seed a east
  | succ t ih =>
    have f : plan.Follows (trace a b c east) := follows _ _ _
    have h : plan.Installed (trace a b c east 0) := installed _ _
    have d := (f.actual h t).center.trans (control ⟨_,by omega⟩)
    exact applied (tick (ih (by omega)) d) (t+1) b c

theorem before (a b c : Bool) (east : Row) (t : Nat) (l : t<118) :
    (incoming t (coil a b c t)).testBit 2=step (trace a b c east t) 3 := by
  have f : plan.Follows (trace a b c east) := follows _ _ _
  have h : plan.Installed (trace a b c east 0) := installed _ _
  have d := (f.actual h t).center.trans (control ⟨_,by omega⟩)
  exact tick (known a b c east t (by omega)) d 2 (by omega)

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Carrier
