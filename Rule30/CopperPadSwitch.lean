import Rule30.CopperPadStart

/-! At contact the two branches agree throughout the entire cone
needed by the sender, except for the genuine raw tap. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass.Queue
open Fast (Top)
open Tower.Sentry.Canal

variable (n : Nat) (b : Bool)

def rays (b : Bool) : Nat := if b then 31 else 30

theorem crown : Top (start n b) (pin n) (rays b) := by
  intro i
  cases i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,start,if_pos rfl]
    cases b <;> decide
  | succ i =>
    rw [start,if_neg (by omega),show pin n+↑(i+1:Nat)=29+↑(i+2:Nat)-↑(span n) by
      unfold pin date;omega,←strip n (covered n) _ (by omega),previous]
    have a : (0x3d:Nat)>>>2=rays b>>>1 := by cases b <;> decide
    rw [show i+2=2+i by omega,show i+1=1+i by omega,
      ←Nat.testBit_shiftRight,a,Nat.testBit_shiftRight]

theorem lastStep (i : Int) (l : -73≤i) :
    run (start n b) (span n) i=(if i=30 then b else run (base n) (span n) i) := by
  rw [strip n (support n b) _ l,start,strip n (covered n) _ l]
  simp only [show i-↑(span n)=pin n ↔ i=30 by unfold pin date;omega]

theorem active (i : Int) (l : -72≤i) :
    run (start n true) (date n) i=plate true i := by
  have a : run (base n) (span n) 29=true := previous n 0
  have c : run (base n) (span n) 31=true := previous n 2
  rw [switched,←restored n,date,run,run,step,step,
    lastStep n _ _ (by omega),lastStep n _ _ (by omega),lastStep n _ _ (by omega)]
  by_cases x : i=31
  · rw [x,if_pos rfl,if_pos (by decide : (31:Int)-1=30),if_neg (by decide),c]
    rfl
  rw [if_neg x,if_neg (by omega)]
  by_cases y : i=30
  · rw [y,if_pos rfl,if_neg (by decide),show (30:Int)+1=31 from rfl,c]
    simp [localRule]
  rw [if_neg y]
  by_cases z : i=29
  · rw [z,if_pos (by decide : (29:Int)+1=30),a]
    rfl
  rw [if_neg (by omega)]

theorem window (i : Int) (l : -72≤i) :
    run (start n b) (date n) i=plate b i := by
  cases b
  · rw [standby,restored]
  exact active n i l

theorem signal : run (start n b) (date n) 31=(!b) := by
  rw [window _ _ _ (by decide),polarity]

theorem noEarly (t : Nat) (l : t≤date n) : ¬alarm (run (start n b) t) := by
  refine early (b:=b) (support n b) ?_ (enough n).1 t l
  intro i
  rw [window _ _ _ (by omega),atTop]

end Rule30.Copper.Pad
