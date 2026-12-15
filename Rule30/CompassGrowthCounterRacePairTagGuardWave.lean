import Rule30.CompassGrowthCounterRacePairTagGuard

/-!
A deletion leaves exactly 010 at sites 8 through 10. Even with
an arbitrary right tail the next ten ticks distinguish exhaustion
from the remaining nonempty tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Guard
open Queue.Flare (Valid Band back bit)
open Center (word_bit)
open Center.Reverse (word short)
open Beacon (Marker)

private def trim : Nat → Nat
  | 0 => 0x4040404
  | 1 => 0x44400440
  | 2 => 0x400040
  | 3 => 0x4040400
  | 4 => 0x10100000
  | 5 => 0x800080
  | 6 => 0x20002
  | 7 => 0x4040004
  | 8 => 0x40404000
  | 9 => 0x40004
  | _ => 0x40004000

private def center (t : Nat) : Int := 8-↑(t/2)
private def angle (t : Nat) := Queue.Flare.phase (2+t)

private theorem valid (n : Nat) (h : n<10) :
    Valid (angle n) (decide (n%2=1)) 5 (trim n) (trim (n+1)) := by
  rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


variable {z : Row} {t : Nat}

private theorem base (a : Marker z 0) :
    Band (put z false) (center 0) (angle 0) 5 (trim 0) := by
  refine ⟨(launch a).1,?_⟩
  have g : ∀i : Fin 32,i.val.testBit 0=false → i.val.testBit 1=true →
      i.val.testBit 2=false → (trim 0).testBit i.val=true := by decide +kernel
  apply g ⟨word _ _ 5,Center.Reverse.short ..⟩
  · rw [word_bit _ _ (by decide)]
    change put z false 8=false
    rw [put,Growth.replace,if_neg (by decide)]
    exact a.one
  · rw [word_bit _ _ (by decide)]
    change put z false 9=true
    rw [put,Growth.replace,if_pos rfl];rfl
  rw [word_bit _ _ (by decide)]
  change put z false 10=false
  rw [put,Growth.replace,if_neg (by decide)]
  exact a.three

private theorem trim_run (a : Marker z 0) (h : t≤10) :
    Band (run (put z false) t) (center t) (angle t) 5 (trim t) := by
  induction t with
  | zero => exact base a
  | succ t ih =>
    have g := (ih (by omega)).next (valid _ h)
    rw [show center t-back (decide (t%2=1))=center (t+1) by
      unfold center back;split <;> simp_all only [decide_eq_true_eq] <;> omega] at g
    apply g.phase
    unfold angle Queue.Flare.phase back
    split <;> simp_all only [decide_eq_true_eq] <;> omega


private def point (t v : Nat) (i : Int) :=
  if i<center t then bit (angle t+(i-center t))
  else v.testBit (i-center t).toNat

private theorem sample_of (h : Band z (center t) (angle t) 5 (trim t))
    {i : Int} (l : i<center t+5) :
    z i=point t (word z (center t) 5) i := by
  unfold point
  split
  · exact h.1 i (by omega)
  rw [word_bit _ _ (by omega),show center t+↑(i-center t).toNat=i by omega]

private def low (z : Row) :=
  (z (-1)=true ∧ z 6=true ∧ z 7=true ∧ z 8=true) ∨
  (z 4=true ∧ z 6=false ∧ z 7=false ∧ z 8=true) ∨ small z

private theorem lower (d : detect z) : low z := by
  have a := word_bit z 6 (show 0<5 by decide)
  have b := word_bit z 6 (show 1<5 by decide)
  have c := word_bit z 6 (show 2<5 by decide)
  rcases d with ⟨e,h⟩|⟨e,h⟩|h
  · rw [e] at a b c
    exact .inl ⟨h,a.symm,b.symm,c.symm⟩
  · rw [e] at a b c
    exact .inr (.inl ⟨h,a.symm,b.symm,c.symm⟩)
  exact .inr (.inr h)

private theorem quiet (h : Band z (center t) (angle t) 5 (trim t)) (l : t<10) :
    ¬detect z := by
  intro d
  have f := lower d
  rw [low,small,sample_of h (i:=-1) (by unfold center;omega),
    sample_of h (i:=2) (by unfold center;omega),sample_of h (i:=3) (by unfold center;omega),
    sample_of h (i:=4) (by unfold center;omega),sample_of h (i:=6) (by unfold center;omega),
    sample_of h (i:=7) (by unfold center;omega),sample_of h (i:=8) (by unfold center;omega)] at f
  exact (by unfold low small;decide +kernel : ∀u : Fin 10,∀v : Fin 32,(trim u.val).testBit v.val=true →
    ¬low (point u.val v.val)) ⟨t,l⟩ ⟨word _ _ 5,Center.Reverse.short ..⟩ h.2 f

private theorem hit (h : Band z (center 10) (angle 10) 5 (trim 10)) : small z := by
  rw [small,sample_of h (i:=2) (by decide),sample_of h (i:=3) (by decide),
    sample_of h (i:=4) (by decide)]
  exact (by unfold small;decide +kernel : ∀v : Fin 32,(trim 10).testBit v.val=true →
    small (point 10 v.val)) ⟨word _ _ 5,Center.Reverse.short ..⟩ h.2

theorem erased (a : Marker z 0) : first (run (put z false)) 10 :=
  ⟨.inr (.inr (hit (trim_run a (by decide)))),fun _ l => quiet (trim_run a (by omega)) l⟩

end Guard

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
