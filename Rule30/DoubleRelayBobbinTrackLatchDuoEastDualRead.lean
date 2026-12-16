import Rule30.DoubleRelayBobbinTrackLatchDuoEastDual

/-! Two opposite windows on the same unmodified program. A single
original moving edit always activates the previously silent window.
It need not erase the previously active one. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank.Dual
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (P v : Word)

def read (y : Row) (t i d n : Nat) :=
  seen y (later P v i d n-t) (here P v i d n) (span P v i d)

theorem forced (i d n : Nat) {y : Row} {t : Nat}
    (b : run y (later P v i d n-t) (pin P v i (later P v i d n))=true) :
    read P v y t i d n := by
  apply Classical.byContradiction
  intro r
  have z := quiet.mp (show ¬seen _ _ _ _ from r)
  have u := within P v i d n
  rw [at_pin,show date P v i (index P v i d n)=launch P v i d n from rfl] at u
  unfold here at z
  unfold later pin at b
  unfold pin at u
  exact Bool.false_ne_true ((z _ (by omega) (by omega)).symm.trans b)

variable {P v} {H : Prop} {i t : Nat}

theorem silent (h : Emitter P v H) (b : samples P v true i=true) (d n : Nat) :
    ¬read P v (row P v) 0 i d n := by
  rw [read,Nat.sub_zero]
  apply quiet.mpr
  intro a l u
  obtain ⟨r,_,z⟩ := expansion h i d n
  rw [phase,b,if_pos rfl] at z
  have e : (gate P v).P*(2^(3*i+2+width P v i d)*r)+1=later P v i d n := by
    have m : (gate P v).P*(2^(3*i+2+width P v i d)*r)=band P v i d*r := by
      rw [band,stepSize,Nat.pow_add 2 (3*i+2),Nat.pow_add 2 (3*i) 2,show 2^2=4 from rfl]
      ac_rfl
    rw [m];omega
  have p := tap_gap P v i (width P v i d)
  have q := radius P v i
  rw [tap] at p
  unfold here post anchor lag at l u
  unfold span at l u
  have g := (gate P v).periodic 0 (3*i+2+width P v i d) r
    (a-↑(later P v i d n)) (by unfold later;unfold width lag at p ⊢;omega)
  rw [Nat.zero_add,(gate P v).fromSeed,(gate P v).fromSeed,e,
    Nat.mul_zero,Nat.zero_add,Ruler.frame,Ruler.frame,Int.sub_add_cancel] at g
  rw [row,TrackOrigin.literalRow]
  refine g.trans ?_
  apply ((gate P v).e.start.after 1).2
  rw [show (gate P v).e.site=0 from rfl]
  unfold later;omega

theorem complement (h : Emitter P v H) (i d n : Nat) :
    read P v (row P v) 0 i d n ↔ samples P v true i=false := by
  cases b : samples P v true i with
  | false =>
    apply iff_of_true _ rfl
    apply forced P v i d n
    rw [Nat.sub_zero,reversed h,b]
    rfl
  | true =>
    simp [silent h b]

theorem pressed (h : Emitter P v H) (b : samples P v true i=true) (d n : Nat)
    (l : t≤tick P v i) :
    read P v (insert P v i t) t i d n := by
  have lt : t≤later P v i d n := by rw [later,spend];omega
  have e := (changed P v i t).after (later P v i d n-t)
  rw [←run_add,Nat.add_sub_of_le lt,show pin P v i t+↑(later P v i d n-t)=
    pin P v i (later P v i d n) by unfold pin;omega] at e
  apply forced P v i d n
  rw [Bool.eq_not_of_ne e.1,reversed h,b]
  rfl

def difference (P v : Word) (i t d n : Nat) :=
  (¬listen P v (row P v) 0 i d n ∧ listen P v (insert P v i t) t i d n) ∨
  (¬read P v (row P v) 0 i d n ∧ read P v (insert P v i t) t i d n)

theorem responds (h : Emitter P v H) (l : t≤tick P v i) (d n : Nat) :
    difference P v i t d n := by
  cases b : samples P v true i
  · exact Or.inl ⟨(linked h b d n).1,linked_ray P v b d n (by rw [spend];omega)⟩
  exact Or.inr ⟨silent h b d n,pressed h b d n l⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank.Dual
