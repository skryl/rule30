import Rule30.PentaLogicCycle

/-! Two reports from the same loaded word. Intervene only on the
specific singleton sampled at command five. The first 1320 ticks
include eight post-intervention steps before the next full cycle. -/
namespace Rule30.Penta.Logic.Channel
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
set_option Elab.async false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2400
variable {x : Row} {v : Nat}

theorem load (h : Top x 0 v) : Top (input x) 6 (v <<< 2) := by
  intro i
  exact tape (n:=i) (w:=v) (x:=x) (fun j _ => by rw [←h,Int.zero_add]) i (by omega)

theorem start (h : Top x 0 v) :
    Top (run (input x) 1312) 6 (begin3 (blocks (v <<< 2) 119)) := by
  rw [show 1312=11*119+3 by decide]
  exact part (pool x) (load h) 119 3

theorem hit (h : Top (run x 1312) 6 v) : Top (veto x 1312 1329) 6 (v ^^^ 2^1323) := by
  intro i
  rw [veto,Nat.testBit_xor,Nat.testBit_two_pow,h]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem after (h : Top x 0 v) :
    Top (run (veto (input x) 1312 1329) 8) 6
      (end8 (begin3 (blocks (v <<< 2) 119) ^^^ 2^1323)) := by
  have z (j : Nat) (l : j<8) : run (veto (input x) 1312 1329) j 5=drive (3+j) := by
    rw [clear _ _ _ (by omega),neighborhood (pool x),drive,drive,
      show (1312+j)%11=(3+j)%11 by omega]
  exact simulate (hit (start h)) z

theorem ordinary (h : Top x 0 v) : sample x 6872=measure v false := by
  have z := part (pool x) (load h) 624 8 0
  rw [show 11*624+8=6872 by decide,Int.natCast_zero,Int.add_zero] at z
  exact z

theorem editedRead (h : Top x 0 v) : edited x 6872 1312 1329=measure v true := by
  have f := resetAfter (pool x) (by decide : (1312+8)%11=0) (by decide : 8+↑(8:Nat)≤(1329:Int))
  have z := part f (after h) 504 8 0
  rw [←run_add,show 8+(11*504+8)=6872-1312 by decide,Int.natCast_zero,Int.add_zero] at z
  exact z

theorem authorized : Recovery 6872 1312 8 1329 :=
  ⟨by unfold Opens;decide,by decide,by decide,by decide⟩

end Rule30.Penta.Logic.Channel
