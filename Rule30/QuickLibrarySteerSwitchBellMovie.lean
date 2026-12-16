import Rule30.QuickLibrarySteerSwitchBellAction

namespace Rule30.Quick.Seven.Library.Steer.Switch.Bell
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue

/-! The auxiliary preimage below exists only to transfer
Flare's all-tick proof to an edited trajectory. It is never used
to encode an ordinary or a diagnostic run. -/

theorem witness {v : List Action} {x : Row} {t : Nat} {j : Int} {s : Bool}
    (h : Board (run x t) j (v.map Action.raw) s)
    (f : Fits (horizon v t) (dest v j)) :
    ∃z : Row,Port (run z (horizon v t)) (dest v j) ∧
      run z (horizon v t) (dest v j)=(!eval (v.map Action.sent) s) ∧
      ∀u,run z u 2=(if u<t then run x u 2 else movie v (run x t) j (u-t)) := by
  induction v generalizing x t j s with
  | nil =>
    refine ⟨x,full h,?_,?_⟩
    · have g := h.result.2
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
    have e : horizon (a::v) t=horizon v (t+81) := by unfold horizon period;simp;omega
    have p : dest (a::v) j=dest v (j-30) := by unfold dest;simp;omega
    have k : Board (run y (t+81)) (j-30) (v.map Action.raw) (a.sent.act s) := by
      rw [run_add,r]
      exact (a.board h).next
    obtain ⟨z,g,b,m⟩ := ih k (by rwa [←e,←p])
    rw [←e,←p] at g b
    unfold d at r
    refine ⟨z,g,b,?_⟩
    intro u
    by_cases l : u<t
    · have lt : u≤horizon (a::v) t := by unfold horizon;omega
      rw [if_pos l,(f.exterior g lt) _ (by decide),(f.exterior (full h) lt) _ (by decide)]
    rw [if_neg l,m,movie]
    by_cases z : u<t+81
    · rw [if_pos z,if_pos (by omega),←r,←run_add,Nat.add_sub_of_le (by omega)]
    rw [if_neg z,if_neg (by omega),run_add y t 81,r,show u-t-81=u-(t+81) by omega]

theorem trace (v : List Action) (s : Bool) :
    Verdict (movie v (code (v.map Action.raw) s) (origin v.length))
      (!eval (v.map Action.sent) s) (Flare.Pin.due (period v.length)) := by
  let x := code (v.map Action.raw) s
  have h : Board (run x 0) (origin v.length) (v.map Action.raw) s := by
    have q := loaded (v.map Action.raw) s
    rw [List.length_map] at q
    exact q
  have p : dest v (origin v.length)=place (period v.length) := by unfold dest origin;omega
  have e : horizon v 0=period v.length := Nat.zero_add _
  have f : Fits (horizon v 0) (dest v (origin v.length)) := by
    rw [e,p];exact Flare.Pin.ready _
  obtain ⟨z,g,b,m⟩ := witness h f
  have r := Flare.Pin.Passage.record g f
  rw [b,e,p] at r
  have k : (fun u => run z u 2)=movie v x (origin v.length) := by
    funext u
    simpa only [Nat.not_lt_zero,if_false,Nat.sub_zero] using m u
  rw [k] at r
  exact r

end Rule30.Quick.Seven.Library.Steer.Switch.Bell
