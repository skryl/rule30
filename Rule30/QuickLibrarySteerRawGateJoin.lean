import Rule30.QuickLibrarySteerRawGateTable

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

variable {x : Row} {j : Int} {o : Op} {s d : Bool}

theorem output (h : Has x (j-10) 11 (stripe o s d)) :
    run x 6 (j-4)=gate o s d := by
  obtain ⟨_,_,_,_,m,p,_⟩ := data o s d
  have e := Cone.sound h m 0 (by decide)
  rw [p,show j-10+↑(6:Nat)+↑(0:Nat)=j-4 by omega] at e
  exact e.symm

theorem same (h : Has x (j-10) 11 (stripe o s d)) (t : Fin 6) :
    let q := j-4-↑(6:Nat)+↑t.val
    pair o t=(run x t.val q,run x t.val (q+1)) := by
  obtain ⟨_,_,_,_,_,_,g⟩ := data o s d
  have a := Cone.sound h (g t).1
  rw [(g t).2,a 0 (by decide),a 1 (by decide)]
  dsimp only
  congr 2 <;> omega

/-! Prescribe a complete western continuation. Only the two
time histories strictly before contact are needed. -/

variable {t : Nat} {j : Int} {x y : Row}

theorem join (f : Fin t → Bool × Bool)
    (a : ∀i<j-↑t,x i=west t f (j-1) y i)
    (b : ∀u : Fin t,let q := j-↑t+↑u.val
      f u=(run x u.val q,run x u.val (q+1))) :
    ∀i<j,run x t i=y i := by
  let v : Row := fun i => if i<j then y i else run x t i
  let z := Back.repair x t (j-1) v
  have r := Back.restore (x:=x) (y:=v) (t:=t) (r:=j-1)
    (fun i l => by dsimp only [v];rw [if_neg (by omega)])
  have e : x=z := by
    funext i
    by_cases l : i<j-↑t
    · rw [a i l]
      apply DoubleRelay.Bobbin.Track.Quiet.Dock.solve
      · intro p u
        rw [show run z t=v from r.1];dsimp only [v];rw [if_pos (by omega)]
      · intro s
        rw [show z=Back.repair x t (j-1) v from rfl]
        dsimp only
        rw [Int.sub_add_cancel,b s]
        rw [r.2 _ (by omega) _ (by omega),r.2 _ (by omega) _ (by omega)]
      omega
    exact (r.2 0 (by omega) i (by omega)).symm
  intro i h
  rw [e,show run z t=v from r.1];dsimp only [v];rw [if_pos h]

theorem applyGate {o : Op} {s d : Bool}
    (h : Has x (j-10) 11 (stripe o s d))
    (l : ∀i<j-10,x i=west 6 (pair o) (j-5) y i) :
    (∀i<j-4,run x 6 i=y i) ∧ run x 6 (j-4)=gate o s d := by
  refine ⟨?_,output h⟩
  rw [show j-5=j-4-1 by omega] at l
  exact join (pair o) (fun i u => l i (by omega)) (same h)

end Rule30.Quick.Seven.Library.Steer.RawGate
