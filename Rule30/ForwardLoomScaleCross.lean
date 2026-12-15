import Rule30.ForwardLoomScalePlan

/-! A shortfall gives an exact crossing at the stationary detector,
with at least one untouched Weigh block still ahead of the pulse. -/
namespace Rule30.ForwardLoom.Scale
open HiddenTile Weave Weave.Block
open Ruler (frame)

theorem top : mark=field weigh 2>>>1337 ∧ mark.testBit 64=false := by
  decide +kernel

theorem crossing {x : Row} {bs : List Block} {t : Nat}
    (h : Hot (frame x t) (-↑t) false (weigh::bs)) : detector.fires (run x t) := by
  rw [fires]
  intro i hi
  by_cases e : i=64
  · have z := (h.2 0 (by decide)).trans (live false).1
    rw [Int.natCast_zero,Int.add_zero] at z
    rw [e,top.2,show (-64:Int)-↑t+↑(64:Nat)= -↑t by omega,z]
  have a := h.1
  rw [Cold] at a
  have z := a.1 (1337+i) (by change 1337+i<1401;omega)
  rw [show span weigh=1401 from rfl] at z
  rw [show (-64:Int)-↑t+↑i= -↑t-↑(1401:Nat)+↑(1337+i) by omega,z,top.1,Nat.testBit_shiftRight]
  rfl

def count (w : Script) (s : Bool) := 3*score w s+2
def whenHit (w : Script) (s : Bool) := duration (line w (count w s)) s

theorem date (w : Script) (s : Bool) :
    whenHit w s=3887+base (expand w)+4203*score w s := by
  rw [whenHit,(timing _ _ _).2,count]
  omega

theorem position (w : Script) (s : Bool) :
    start w-↑(width (line w (count w s)))= -↑(whenHit w s) := by
  rw [size_line,start,date,count]
  omega

private theorem combine (n m : Nat) :
    List.replicate n weigh++List.replicate m weigh=List.replicate (n+m) weigh := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

theorem positive {w : Script} {k : Nat} {s : Bool} {x : Row}
    (h : Loaded x (start w) (wire w k)) (v : x (start w+957)=s)
    (u : score w s<k) : detector.fires (run x (whenHit w s)) := by
  let r := 3*k-(count w s+1)
  have split :
      wire w k=line w (count w s)++(weigh::track r) := by
    rw [wire,line,line,List.append_assoc,track,track,track,←List.replicate_succ,
      combine,show count w s+(r+1)=3*k by unfold r count;omega]
  rw [split] at h
  have g := h.cross v
  rw [position,(timing w (count w s) s).1] at g
  exact crossing g

end Rule30.ForwardLoom.Scale
