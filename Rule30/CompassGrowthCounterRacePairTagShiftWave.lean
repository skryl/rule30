import Rule30.CompassGrowthCounterRacePairTagNandWindow

/-!
The standard incoming wave starts with three ones and a blank
tail. A narrower set of five-bit prefixes than the general Flare
invariant suffices for this start. It fixes the final three bits
of the empty-command signature at the six stationary sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
open Queue.Flare (Band Valid bit)
open Center.Reverse (word)

def mask : Nat → Nat
  | 0 => 0x8080
  | 1 => 0x2020202
  | 2 => 0x10100010
  | 3 => 0x40404040
  | 4 => 0x800080
  | 5 => 0x1010100
  | 6 => 0x2020000
  | 7 => 0x8008000
  | 8 => 0x10001
  | 9 => 0x1010001
  | 10 => 0x2020002
  | 11 => 0x4044004
  | 12 => 0x40404040
  | 13 => 0x4040404
  | 14 => 0x10101000
  | 15 => 0x800080
  | 16 => 0x20002
  | 17 => 0x4040004
  | 18 => 0x40404000
  | 19 => 0x40004
  | 20 => 0x40004000
  | 21 => 0x40004
  | 22 => 0x20002000
  | 23 => 0x200020
  | 24 => 0x1000100
  | _ => 0x10001000

private theorem valid (s : Nat) (l : s<26) :
    Valid (Queue.Flare.phase (18+s)) (decide (s%2=1)) 5 (mask s) (mask ((s+1)%26)) := by
  rcases show s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨
    s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 ∨
    s=19 ∨ s=20 ∨ s=21 ∨ s=22 ∨ s=23 ∨ s=24 ∨ s=25 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


def wireOrigin (n : Nat) := Queue.Flare.site (11*n+1)

theorem moving (n t : Nat) :
    Band (run (upper n) t) (Queue.Flare.center (wireOrigin n) (18+t))
      (Queue.Flare.phase (18+t)) 5 (mask (t%26)) := by
  induction t with
  | zero =>
    refine ⟨(incoming n).1,?_⟩
    rw [show Queue.Flare.center (wireOrigin n) (18+0)=head n by
      unfold Queue.Flare.center wireOrigin Queue.Flare.site head;omega,run]
    have f : word (upper n) (head n) 5=word (fun j => decide (j<3)) 0 5 := by
      apply Center.words_equal
      intro i h
      rw [upper,if_neg (by omega)]
      simp
    rw [f];decide +kernel
  | succ t ih =>
    have h : Band (run (upper n) t) (Queue.Flare.center (wireOrigin n) (18+t)) (Queue.Flare.phase (18+t%26))
        5 (mask (t%26)) := ih.phase (by
          rw [Queue.Flare.modulo (18+t),Queue.Flare.modulo (18+t%26),
            show (18+t)%26=(18+t%26)%26 by omega])
    have e := h.next (valid (t%26) (by omega))
    rw [show Queue.Flare.center (wireOrigin n) (18+t)-Queue.Flare.back (decide (t%26%2=1))=Queue.Flare.center (wireOrigin n) (18+(t+1))
        by unfold Queue.Flare.center Queue.Flare.back;split <;> simp_all only [decide_eq_true_eq] <;> omega,
      show (t%26+1)%26=(t+1)%26 by omega] at e
    apply e.phase
    rw [Queue.Flare.modulo (18+(t+1)),show (18+(t+1))%26=(18+t%26+1)%26 by omega,
      ←Queue.Flare.modulo]
    unfold Queue.Flare.phase Queue.Flare.back
    split <;> simp_all only [decide_eq_true_eq] <;> omega


def finish (y : Nat) := 286*y+9

theorem packet (y : Nat) : Nand.endNow (run (upper y) (finish y)) := by
  have p := (moving y (finish y)).2
  rw [show finish y%26=9 by unfold finish;omega,
    show Queue.Flare.center (wireOrigin y) (18+finish y)=9 by
      unfold Queue.Flare.center wireOrigin Queue.Flare.site finish;omega] at p
  have h := (by decide +kernel : ∀i : Fin 32,(mask 9).testBit i.val=true →
      i.val.testBit 0=false ∧ i.val.testBit 1=false ∧ i.val.testBit 2=false)
    ⟨word _ _ 5,Center.Reverse.short ..⟩ p
  dsimp only at h
  repeat' rw [Center.word_bit _ _ (by decide)] at h
  have q (j : Int) (l : j≤8) : run (upper y) (finish y) j=bit (12+39*9+j) := by
    rw [before _ _ (by unfold head finish;omega),periodic]
    apply Queue.Flare.same
    unfold finish;omega
  exact ⟨(q _ (by decide)).trans (by decide),(q _ (by decide)).trans (by decide),
    (q _ (by decide)).trans (by decide),h⟩

theorem absent (y : Nat) {t : Nat} (l : t<finish y) : ¬Nand.endNow (run (upper y) t) := by
  have m (j : Int) (h : j<head y-↑(t/2)) : run (upper y) t j=bit (12+39*↑(t%11)+j) := by
    rw [before _ _ h,periodic]
    apply Queue.Flare.same;omega
  unfold finish at l
  by_cases a : t≤286*y+3
  · rw [Nand.endNow]
    repeat' rw [m _ (by unfold head;omega)]
    exact (by unfold Nand.endNow;decide +kernel :
      ∀i : Fin 11,¬Nand.endNow (fun j => bit (12+39*↑i.val+j))) ⟨t%11,by omega⟩
  rintro ⟨u,v,w,_,g,_⟩
  have b : t=286*y+6 := by
    rw [m _ (by unfold head;omega)] at u v w
    have f := (by decide +kernel : ∀i : Fin 11,
      bit (12+39*↑i.val+6)=false → bit (12+39*↑i.val+7)=true →
      bit (12+39*↑i.val+8)=false → i.val=6 ∨ i.val=9)
      ⟨t%11,by omega⟩ u v w
    dsimp only at f
    omega
  have p := (moving y t).2
  rw [show t%26=6 by omega,show Queue.Flare.center (wireOrigin y) (18+t)=10 by
    unfold Queue.Flare.center wireOrigin Queue.Flare.site;omega] at p
  have h := (by decide +kernel :
      ∀i : Fin 32,(mask 6).testBit i.val=true → i.val.testBit 0=true)
    ⟨word _ _ 5,Center.Reverse.short ..⟩ p
  dsimp only at h
  rw [Center.word_bit _ _ (by decide)] at h
  exact Bool.false_ne_true (g.symm.trans h)

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
