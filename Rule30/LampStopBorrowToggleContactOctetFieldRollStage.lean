import Rule30.LampStopBorrowToggleContactOctetFieldRollCheck

/-!
The two guard sites repeat the start of the periodic eastern
background at the top of the strip and copy the first two header
bits into the top of every independent lane.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8500

private theorem upper : ∀c : Fin 4,∀i : Fin 214,
    mask.testBit i.val=decide (i.val<212) ∧
      (c.val*pins).testBit i.val=false := by
  decide +kernel

private theorem ordinary : ∀r : Fin 512,∀i : Fin 14,
    mask.testBit (offset r.val+i.val)=decide (i.val<12) := by
  decide +kernel

private theorem lower : ∀r : Fin 512,∀i : Fin 14,∀c : Fin 4,
    (c.val*pins).testBit (offset r.val+i.val)=
      (decide (12≤i.val) && c.val.testBit (i.val-12)) := by
  decide +kernel

structure Lane (x : Row) (r v : Nat) : Prop where
  index : r<512
  east : periodic x
  header : Has x 9 212 v
  body : ∀i,i<12 → v.testBit (offset r+i)=x (-3+↑i)

variable {x : Row} {r v i k : Nat}

private theorem Lane.guard (h : Lane x r v) (l : i<214) :
    (fill v).testBit i=x (9+↑i) := by
  obtain ⟨a,b⟩ := upper ⟨v%4,by omega⟩ ⟨i,l⟩
  dsimp only at a b
  rw [fill,Nat.testBit_or,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,show 4=2^2 by rfl,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,a,b,Bool.or_false]
  by_cases g : i<212
  · rw [h.header _ g,decide_eq_true g,decide_eq_false (show ¬i≥212 by omega)]
    simp
  rw [decide_eq_false g,decide_eq_true (show i≥212 by omega),
    decide_eq_true (show i-212<2 by omega),h.header (192+(i-212)) (by omega),
    show 9+↑i=(9+↑(192+(i-212):Nat)+20:Int) by omega,h.east _ (by omega)]
  simp

private theorem Lane.slot (h : Lane x r v) (l : i<14) :
    (fill v).testBit (offset r+i)=x (-3+↑i) := by
  have a := ordinary ⟨r,h.index⟩ ⟨i,l⟩
  have b := lower ⟨r,h.index⟩ ⟨i,l⟩ ⟨v%4,by omega⟩
  dsimp only at a b
  rw [fill,Nat.testBit_or,Nat.testBit_and,Nat.testBit_or,a,b,
    Nat.testBit_shiftLeft,show 4=2^2 by rfl,Nat.testBit_mod_two_pow,
    decide_eq_false (show ¬offset r+i-212<2 by unfold offset;omega),Bool.false_and,
    Bool.and_false,Bool.false_or,Nat.testBit_mod_two_pow]
  by_cases g : i<12
  · rw [h.body _ g,decide_eq_true g,decide_eq_false (show ¬12≤i by omega)]
    simp
  rw [decide_eq_false g,decide_eq_true (show 12≤i by omega),
    decide_eq_true (show i-12<2 by omega),h.header (i-12) (by omega),
    show (9+↑(i-12):Int)=-3+↑i by omega]
  simp

theorem Lane.next (h : Lane x r v) : Lane (frame x 1) r (update v) := by
  refine ⟨h.index,stable h.east 1,?_,?_⟩
  · intro i l
    have a : mask.testBit i=decide (i<212) :=
      (upper 0 ⟨i,by omega⟩).1
    rw [update,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,a,decide_eq_true l,Bool.and_true,
      h.guard (by omega),h.guard (by omega),h.guard (by omega),HiddenTile.advance,
      Ruler.origin,localRule,show 9+↑(1+i:Nat)=(9+↑i+1:Int) by omega,
      show 9+↑(2+i:Nat)=(9+↑i+2:Int) by omega]
  intro i l
  have a : mask.testBit (offset r+i)=decide (i<12) :=
    ordinary ⟨r,h.index⟩ ⟨i,by omega⟩
  rw [update,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,a,decide_eq_true l,Bool.and_true,
    show 1+(offset r+i)=offset r+(i+1) by omega,show 2+(offset r+i)=offset r+(i+2) by omega,
    h.slot (by omega),h.slot (by omega),h.slot (by omega),HiddenTile.advance,
    Ruler.origin,localRule,show -3+↑(i+1:Nat)=(-3+↑i+1:Int) by omega,
    show -3+↑(i+2:Nat)=(-3+↑i+2:Int) by omega]

theorem Lane.move (h : Lane x r v) (n : Nat) :
    Lane (frame x n) r (runBlock v n) := by
  induction n generalizing x v with
  | zero => rw [Ruler.origin,runBlock];exact h
  | succ n ih =>
    rw [runBlock,show n+1=1+n by omega,Ruler.add]
    exact ih h.next

theorem Lane.pass (h : Lane x r (block 0)) (l : k≤128) :
    Lane (frame x (96*k)) r (block k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h
  | succ k ih =>
    rw [←checked k l,Nat.mul_succ,Ruler.add]
    exact (ih (by omega)).move 96

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
