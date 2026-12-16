import Rule30.DoubleRelayBobbinTrackLatchOrderGuard
import Rule30.DoubleRelayBobbinTrackLatchOrderResult

/-! Two elapsed intervals suffice. On the infinite branch a high
either writes nothing or writes at least eight digits beyond at
least twelve pending bits. There is a forbidden range of ratios
between these alternatives. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (gap)
set_option Elab.async false

def Spot (y : Nat → Nat) (i : Nat) :=
  2^26*y (i+1)<y i ∧ y i<2^45*y (i+1)

theorem magnitude (w : Word) (k : Nat) (l : k<w.length) : 4*8^k≤Queue.body w := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => contradiction
    | cons b u => rw [Queue.body];omega
  | succ k ih =>
    cases w with
    | nil => contradiction
    | cons b u =>
      rw [List.length_cons] at l
      have a := ih u (by omega)
      rw [Queue.body,Nat.pow_succ]
      omega

theorem arm (P : Word) (i : Fin (table P).size) :
    Queue.body ((table P).rules i)=0 ∨ 2^23≤Queue.body ((table P).rules i) := by
  have d : ((table P).rules i).length ∈ (List.ofFn (table P).rules).map List.length :=
    List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
  rw [lengths] at d
  simp only [List.mem_cons,List.not_mem_nil,or_false] at d
  by_cases z : ((table P).rules i).length=0
  · rw [List.eq_nil_of_length_eq_zero z]
    exact .inl rfl
  exact .inr (magnitude _ 7 (by omega))

variable {P v : Word} {H : Prop} {launch : Bool} {r : Nat} {y : Nat → Nat}

theorem forbidden (h : Emitter P v H) (n : ¬H) (j : Nat) :
    factor (iterateSource CTS.next (initial P v) j)≤3 ∨
      (2^59≤factor (iterateSource CTS.next (initial P v) j) ∧
       factor (iterateSource CTS.next (initial P v) (j+1))=3) := by
  let x : CTS.Config (table P) := iterateSource CTS.next (initial P v) j
  have l : 12≤x.tape.length := Nat.le_trans
    (Nat.mul_le_mul_left 6 (Width.ongoing h n j)) (guarded P v j).enough
  change factor x≤3 ∨ (2^59≤factor x ∧ _)
  unfold factor
  by_cases z : x.tape.headD false=true
  · rw [if_pos z]
    rcases arm P x.phase with e|e
    · rw [e,Nat.mul_zero];exact .inl (by decide)
    have d : 2^36≤2^(3*x.tape.length) := Nat.pow_le_pow_right (by decide) (by omega)
    have f : 2^59≤2^(3*x.tape.length)*Queue.body ((table P).rules x.phase) :=
      show 2^36*2^23≤_ from Nat.mul_le_mul d e
    right
    refine ⟨Nat.le_trans f (Nat.le_add_left _ _),after P v j ?_⟩
    change x.tape.head?=some true
    cases a : x.tape with
    | nil => rw [a] at z;contradiction
    | cons b u => rw [a] at z;exact congrArg some z
  rw [if_neg z]
  exact .inl (Nat.le_refl _)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order
