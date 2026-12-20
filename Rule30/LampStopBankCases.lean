import Rule30.LampStopBankBroadcast
import Rule30.TrackSpoolForecastCases

/-!
The same universal interpreter instruction at label 61 checks Y.
X is one and Y is either zero or one. The low bit generated on the
first strip decides the next high bit and the fixed alarm. Both
strips use the same layout and the entire second strip is identical.
-/
namespace Rule30.LampStop.Bank.Cases
open TrackSpool.Forecast
open TrackSpool.Forecast.Cases (branch check)
open DoubleRelay.Bobbin Track
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

def data (b : Bool) : List Symbol :=
  let q := branch true
  [check q false b 1,check q false false 0,check q true (!b) 2,check q false false 0]
def sample (b : Bool) := code control (data b)

theorem physical (b : Bool) :
    data b=(Weave.Counter.pack 1 (Weave.Counter.checked
      (⟨branch true,1,(!b).toNat⟩ : Two.Config (Fin Universal.size)) 1)).map
        Weave.Counter.Small.shrink := by
  cases b <;> decide +kernel

theorem valid (b : Bool) : Ready control (data b) := by
  cases b <;> simp [Ready,data,Track.kind,TrackSpool.Forecast.Cases.broadcast,Track.count,
    TrackSpool.Forecast.Cases.flags]

theorem signal (b : Bool) : (data b).any control.flag=b := by
  simp [data,TrackSpool.Forecast.Cases.flags]

theorem responseAt (b p : Bool) : response control (data b) p=⟨p,p⟩ := by
  cases b <;> cases p <;> decide +kernel

theorem accepts (b p : Bool) : testHead control (data b) ⟨p,p⟩=p := by
  cases b <;> cases p <;> decide +kernel

theorem boards (b : Bool) :
    orders (second control (data b))=orders (second control (data false)) ∧
    judge (testHead control (data b))=judge (testHead control (data false)) := by
  cases b <;> decide +kernel

theorem downstream (b : Bool) (i : Int) (l : i<port 8 4) :
    run (sample b) (stamp 4) i=run (sample false) (stamp 4) i := by
  have h (p : Bool) := (ready zero (first control (data p)) (second control (data p))
    (testHead control (data p))).2 i l
  have q := h b
  rw [script,(boards b).1,(boards b).2] at q
  exact q.trans (h false).symm

theorem result (b : Bool) :
    let x := sample b
    given x 4=b ∧ endPair (run x) 4=⟨b,b⟩ ∧
    endPair (edited x 4) 4=⟨!b,!b⟩ ∧
    (∀t,detector.fires (run x t) ↔ t=date 8 ∧ b=true) ∧
    (∀t,detector.fires (edited x 4 t) ↔ t=date 8 ∧ b=false) := by
  have h := cause control (Weave.Counter.Small.nonempty Universal.program) (valid b) rfl
  dsimp only at h
  rw [signal] at h
  have z := h.1
  simp only [z,responseAt,accepts,Bool.not_eq_true'] at h
  exact ⟨z,h.2⟩

end Rule30.LampStop.Bank.Cases
