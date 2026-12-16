import Rule30.HiddenTileHollyNinePeriod
import Rule30.HiddenTileAshLane

/-! The earliest launcher phase causes one isolated missing high at
relative site -85. All eight other inputs leave the stock signal
intact. The entire region farther west stays clear. -/
namespace Rule30.HiddenTile.Holly.Home.Nine

open Ruler (frame)
open Rotor.Front.Pair.Compass (stock bit)
open Stride (elapsed checkSteps parse sound)
open Rule30.Packet (evolve Has)

def beat (i : Phase) (t : Nat) : Bool :=
  if i=0 ∧ t=486 then false else stock (66+t) (-85-↑t)

private def course (i : Phase) := parse [
  "33333333333333333333333333333333333333333333333333333333333333333313333333333333333333333333333311",
  "33333333333333333333333333333333333333333333333333333333333333333333333333313333333333333333331331",
  "3333333333333333333333333333333333333333333333333333333333333333333333331333333331331133333333313133",
  "33333333333333333333333333333333333333333333333333333333333333333333333313313133333333333333333333",
  "3333333333333333333333333333333333333333333333333333333333333333333333333333333133313333333113333311",
  "333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333",
  "33333333333333333333333333333333333333333333333333333333333333333333133333333333333333333333133331",
  "333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333",
  "3333333333333333333333333333333333333333333333333333333333333333333333333333333113333333331133313331"][i.val]!

set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 8000

private theorem route (i : Phase) : elapsed (course i)=288 ∧
    checkSteps (evolve (packed i) 288) 904 1448 (packed i) (course i)=true := by
  decide +revert +kernel

private def record (i : Phase) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,v => decide (v.testBit (963-t)=beat i t) && record i k (t+1) (evolve v 1)

private theorem readRecord (i : Phase) (k t v s : Nat) (h : record i k t v=true)
    (l : s<k) : (evolve v s).testBit (963-(t+s))=beat i (t+s) := by
  induction k generalizing t v s with
  | zero => omega
  | succ k ih =>
    rw [record,Bool.and_eq_true,decide_eq_true_eq] at h
    cases s with
    | zero => simpa [evolve] using h.1
    | succ s =>
      rw [show t+s.succ=t+1+s by omega]
      exact ih (t+1) (evolve v 1) s h.2 (by omega)

private theorem checkRecord (i : Phase) : record i 511 0 (packed i)=true := by
  decide +revert +kernel

private theorem scan (i : Phase) (t : Fin 511) :
    (evolve (packed i) t.val).testBit (963-t.val)=beat i t.val := by
  simpa using readRecord i 511 0 (packed i) t.val (checkRecord i) t.isLt

private theorem clearance : ∀i : Phase, -85-↑(tick i)≤gap i-3+1 := by decide +kernel

private theorem more (v m n : Nat) : evolve (evolve v m) n=evolve v (m+n) := by
  induction m generalizing v with
  | zero => rw [Nat.zero_add,evolve]
  | succ m ih => rw [evolve,ih,Nat.succ_add,evolve]

variable {x y : Row} {i : Phase} {t n : Nat} {j : Int}

theorem Trigger.beat (h : Trigger x i) (t : Nat) : run x t (-85)=Nine.beat i t := by
  by_cases q : t<511
  · have a : Has (run x t) (-1048+↑t) (964-t) (evolve (packed i) t) := by
      by_cases u : t<288
      · exact h.raw.after t (by omega)
      have g := sound h.raw (route i).2
      rw [(route i).1] at g
      have f := g.after (m:=964-t) (t-288) (by omega)
      rw [←run_add,more,show 288+(t-288)=t by omega,
        show (-1048:Int)+↑(288:Nat)+↑(t-288:Nat)= -1048+↑t by omega] at f
      exact f
    rw [show (-85:Int)= -1048+↑t+↑(963-t:Nat) by omega,←a _ (by omega)]
    exact scan i ⟨t,q⟩
  have u := times i
  have w := clearance i
  have g := Ash.corridor h.begins (r:=t-tick i) (i:= -85-↑t) (by omega)
  rw [←Ruler.add,show tick i+(t-tick i)=t by omega,
    show 66+tick i+(t-tick i)=66+t by omega,frame,Int.sub_add_cancel] at g
  rwa [Nine.beat,if_neg (by omega)]

theorem stockAt (t : Nat) (j : Int) :
    run (stock 66) t j=stock (66+t) (j-↑t) := by
  rw [←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,Int.sub_add_cancel]

theorem Trigger.west (h : Trigger x i) (t : Nat) (j : Int) (l : j< -85) :
    run x t j=run (stock 66) t j := by
  induction t generalizing j with
  | zero => rw [run,run,h.1 _ (by omega),low,if_pos (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega)]
    by_cases e : j+1< -85
    · rw [ih _ e]
    rw [show j+1= -85 by omega,h.beat,Nine.beat]
    split
    · rename_i a
      have u : run (stock 66) t j=true := by
        rw [show t=486 by omega,show j= -86 by omega,stockAt]
        decide
      rw [u]
      simp [localRule]
    rw [stockAt t (-85)]

theorem Corridor.hears (g : Corridor x n i) (a : rail n-2≤j-↑t) (l : j≤ -85) :
    run x t j=(if j= -85 ∧ i=0 ∧ t=486 then false else stock (66+t) (j-↑t)) := by
  obtain ⟨_,w,h,e⟩ := g
  have s := Ruler.same e t (j-↑t) a
  rw [frame,frame,Int.sub_add_cancel] at s
  rw [s]
  by_cases u : j= -85
  · subst j;rw [h.beat,Nine.beat];simp
  rw [if_neg (by omega),h.west _ _ (by omega),stockAt]

end Rule30.HiddenTile.Holly.Home.Nine
