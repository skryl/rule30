import Rule30.DoubleRelayBobbinTrackLatchOrderLiteral

/-! Retain at least one pulse in three. A productive high in a span
of at most six commands has no high in its next five positions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Miss
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (gap)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

abbrev F (P v : Word) (j : Nat) :=
  factor (iterateSource CTS.next (initial P v) j)
abbrev U (P : Word) := unit (table P)
abbrev T (P v : Word) := Clock.trace P v

theorem later (P v : Word) (l : Bool) (d : a≤b) : T P v l a≤T P v l b := by
  induction d with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (Clock.rising _ _ _ _))

theorem larger (P : Word) (d : a≤b) : U P a≤U P b := by
  induction d with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    unfold U at *
    rw [scaled]
    omega

theorem far (P : Word) (d : b≤j+6) : U P b≤262144*U P j := by
  have q := larger P d
  unfold U at *
  rw [scaled,scaled,scaled,scaled,scaled,scaled] at q
  omega

theorem window (P v : Word) (d : 3<F P v j) (a : j<b) (t : b≤j+5) :
    F P v b=3 := by
  have g := guarded P v j
  have z : (line (table P) (Weave.input v) j).headD false=true := by
    unfold F factor at d
    split at d
    · assumption
    omega
  obtain rfl|rfl|rfl|rfl|rfl :
      b=j+1 ∨ b=j+2 ∨ b=j+3 ∨ b=j+4 ∨ b=j+5 := by omega
  all_goals
    unfold F factor
    change (if (line (table P) (Weave.input v) _).headD false then _ else 3)=3
    repeat rw [HiddenTile.Ivy.Fifo.tick]
    generalize line (table P) (Weave.input v) j=u at *
    cases g with
    | nil => contradiction
    | low h => contradiction
    | high h => rfl

theorem cheap (h : Emitter P v H) (l : Bool) (d : a≤b)
    (z : ∀i,a≤i → i<b → F P v i≤3) :
    T P v l b-T P v l a<4*U P b := by
  induction d with
  | refl => have p : 0<U P a := positive _ _;omega
  | @step j e ih =>
    have r := ih (fun i k u => z i k (by omega))
    have m := Nat.mul_le_mul_left (U P j)
      (show F P v j+extra l≤24 from by have := z j e (by omega);cases l <;> unfold extra <;> simp <;> omega)
    have p : T P v l (j+1)-T P v l j≤U P j*24 :=
      Nat.le_trans (Nat.le_of_eq (duration h l j)) m
    have t : U P (j+1)=U P j*8 := scaled _ _
    change T P v l (j+1)-T P v l a<4*U P (j+1)
    rw [t]
    omega

theorem contains (h : Emitter P v H) (l : Bool) (d : a≤j) (u : j<b) :
    U P j*(F P v j+extra l)≤T P v l b-T P v l a := by
  have m := later P v l d
  have n := later P v l (show j+1≤b from u)
  exact Nat.le_trans (Nat.le_of_eq (duration h l j).symm)
    (by change T P v l (j+1)-T P v l j≤_;omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Miss
