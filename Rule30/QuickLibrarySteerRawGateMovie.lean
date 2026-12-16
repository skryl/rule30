import Rule30.QuickLibrarySteerRawGateAction

namespace Rule30.Quick.Seven.Library.Steer.RawGate
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue
open Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock (west)

/-! The auxiliary preimage below exists only to transfer
Flare's all-tick proof to an edited trajectory. It is never used
to encode an ordinary or a diagnostic run. -/

theorem witness {v : List Action} {x : Row} {t : Nat} {j : Int} {s : Bool}
    (h : Board (run x t) j (v.map Action.cmd) s)
    (f : Fits (finish t v.length) (j-4*↑v.length)) :
    ∃z : Row,Port (run z (finish t v.length)) (j-4*↑v.length) ∧
      run z (finish t v.length) (j-4*↑v.length)=actual v s ∧
      ∀u,run z u 2=(if u<t then run x u 2 else movie v (run x t) j (u-t)) := by
  induction v generalizing x t j s with
  | nil =>
    refine ⟨x,walk h,?_,?_⟩
    · have g := h.output.2
      rw [←run_add] at g
      exact g
    intro u
    rw [movie,←run_add]
    split
    · rfl
    rw [Nat.add_sub_of_le (by omega)]
  | cons a v ih =>
    let d := a.issue (run x t) j
    let y := Back.repair x t j d
    have r : run y t=d := (Back.restore (x:=x) (y:=d) (t:=t) (r:=j)
      (a.bounded (run x t) j)).1
    have e : finish t (a::v).length=finish (t+6) v.length := by unfold finish;simp;omega
    have p : j-4*↑(a::v).length=j-4-4*↑v.length := by simp;omega
    have k : Board (run y (t+6)) (j-4) (v.map Action.cmd) (a.act s) := by
      rw [run_add,r]
      exact (a.board h).next
    obtain ⟨z,g,b,m⟩ := ih k (by rwa [←e,←p])
    rw [←e,←p] at g b
    unfold d at r
    refine ⟨z,g,b,?_⟩
    intro u
    by_cases l : u<t
    · have lt : u≤finish t (a::v).length := by unfold finish;omega
      rw [if_pos l,(f.exterior g lt) _ (by decide),(f.exterior (walk h) lt) _ (by decide)]
    rw [if_neg l,m,movie]
    by_cases z : u<t+6
    · rw [if_pos z,if_pos (by omega),←r,←run_add,Nat.add_sub_of_le (by omega)]
    rw [if_neg z,if_neg (by omega),run_add y t 6,r,show u-t-6=u-(t+6) by omega]

theorem trace (x : Row) (t : Nat) (i : Int) (v : List Action) :
    Verdict (record (mount x t i (v.map Action.cmd)) t (start t v.length) v)
      (actual v (run x t i)) (Flare.Pin.due (finish t v.length)) := by
  have h := beginAt x t i (v.map Action.cmd)
  rw [List.length_map] at h
  have p : start t v.length-4*↑v.length=place (finish t v.length) := by
    unfold start;omega
  have f : Fits (finish t v.length) (start t v.length-4*↑v.length) := by
    rw [p];exact Flare.Pin.ready _
  obtain ⟨z,g,b,m⟩ := witness h f
  have r := Flare.Pin.Passage.record g f
  rw [b,p] at r
  have k : (fun u => run z u 2)=record (mount x t i (v.map Action.cmd)) t (start t v.length) v :=
    funext m
  rw [k] at r
  exact r

end Rule30.Quick.Seven.Library.Steer.RawGate
