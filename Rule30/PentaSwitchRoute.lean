import Rule30.PentaSwitchData
import Rule30.PentaLogicRoute
import Rule30.FlareTidepoolRestart

/-! Transfer the packed calculations to the complete history of
the receiver, before, between and after the two interventions. -/
namespace Rule30.Penta.Switch
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Logic (blocks)
open Logic.Channel (load part simulate)
set_option Elab.async false
variable {x : Row} {n v k i : Nat}

theorem adjustTop (h : Top (run x n) 6 v) (i : Nat) (b : Bool) :
    Top (adjust x n (6+↑i) b) 6 (toggle v i b) := by
  cases b
  · exact h
  intro j
  rw [adjust,toggle,if_pos rfl,if_pos rfl,veto,Nat.testBit_xor,Nat.testBit_two_pow,h]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem driveAfter (h : Pool x) (b : Bool) (g : 8+k≤6+i) (j : Nat) (l : j<k) :
    run (adjust x n (6+↑i) b) j 5=drive (n%11+j) := by
  have q : run (adjust x n (6+↑i) b) j 5=run x (n+j) 5 := by
    cases b
    · exact (congrFun (run_add x n j) 5).symm
    exact clear _ _ _ (by omega)
  rw [q,neighborhood h,drive,drive,show (n+j)%11=(n%11+j)%11 by omega]

theorem atFirst (h : Pool x) (w : Top x 6 (v <<< 2)) (f : Bool) :
    Top (adjust x 187 210 f) 6 (first v f) := by
  have z : Top (run x 187) 6 (blocks (v <<< 2) 17) := Logic.Channel.cycle h w 17
  exact adjustTop z 204 f

theorem atSecond (h : Pool x) (w : Top x 6 v) (g : Bool) :
    Top (run (adjust x 1136 1340 g) 8) 6 (second v g) := by
  have z : Top (run x 1136) 6 (Logic.begin3 (blocks v 103)) := part h w 103 3
  exact simulate (adjustTop z 1334 g)
    (driveAfter h (n:=1136) (i:=1334) g (by decide : 8+8≤6+1334))

def once (x : Row) (s : Int) (f : Bool) :=
  intervene (run x) 187 (210+s) f

def twice (x : Row) (s : Int) (f g : Bool) :=
  intervene (once x s f) 1323 (1340+s) g

theorem firstFree (x : Row) (s : Int) (f : Bool) : Free (once x s f) 187 :=
  restarted (run x) 187 0 _ f

theorem secondFree (x : Row) (s : Int) (f g : Bool) : Free (twice x s f g) 1331 :=
  restarted (once x s f) 1323 8 _ g

theorem link (x : Row) (f g : Bool) :
    Link (twice (input x) 0 f g) (twice (install 7090 x) 227184 f g) 7090 1331 := by
  have a : Recovery (7090-0) 187 0 210 :=
    ⟨by unfold Opens;decide,by decide,by decide,by decide⟩
  have b : Recovery (7090-187) 1136 8 1340 :=
    ⟨by unfold Opens;decide,by decide,by decide,by decide⟩
  have h := ((Link.load x (d:=7090) a.slot).extend a f).extend b g
  rw [show Rotor.Front.Pair.Compass.Queue.Flare.Pin.shift 7090 6=227184 by decide +kernel] at h
  exact h

theorem reads (w : Top x 0 v) (f g : Bool) :
    twice (input x) 0 f g 7090 6=measure v f g := by
  have p := link x f g
  have h := (Link.load x (d:=7090) (by unfold Opens;decide)).extend
    (show Recovery (7090-0) 187 0 210 from
      ⟨by unfold Opens;decide,by decide,by decide,by decide⟩) f
  have r : Top (once (input x) 0 f 187) 6 (first v f) := by
    have z : once (input x) 0 f 187=run (adjust (input x) 187 210 f) 0 :=
      (Free.initial (input x)).edit 187 0 210 f
    rw [z]
    exact atFirst (pool x) (load w) f
  have s : Top (twice (input x) 0 f g 1331) 6 (second (first v f) g) := by
    have z : twice (input x) 0 f g 1331=run (adjust (once (input x) 0 f 187) 1136 1340 g) 8 :=
      (firstFree (input x) 0 f).edit 1136 8 1340 g
    rw [z]
    exact atSecond h.valid.source r g
  have u := part p.valid.source s 523 6 0
  rw [←p.source,Int.natCast_zero,Int.add_zero] at u
  exact u

end Rule30.Penta.Switch
