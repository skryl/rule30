import Rule30.TrackFrontWakeKey

namespace Rule30.TrackFront.Wake
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Edge)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 480000

variable {x : Row} {a d e i j p q m : Int} {t : Nat}

def mass (m : Int) : Nat → Int
  | 0 => m
  | k+1 => mass (4*m) k

def trim (m : Int) : Nat → Int
  | 0 => 0
  | k+1 => trim (4*m) k + 4*m

def margin (m : Int) : Nat → Int
  | 0 => 0
  | k+1 => margin m k + m + 4

theorem lift (s : 0<p) (l : p≤m) (h : Tile (run x t) d (e+trim m t) p) :
    ∃q,0<q ∧ q≤mass m t ∧ Tile x (d-↑t) e q := by
  induction t generalizing d m p with
  | zero =>
    rw [trim,Int.add_zero,run] at h
    exact ⟨p,s,l,by simpa using h⟩
  | succ t ih =>
    rw [run,trim,←Int.add_assoc] at h
    obtain ⟨q,u,v,g⟩ := back s l h
    rw [mass,show d-↑(t+1:Nat)=d-1-↑t by omega]
    exact ih u v g

theorem room (s : 0<m) (t : Nat) : 0≤margin m t := by
  induction t with
  | zero => exact Int.le_refl _
  | succ t ih => rw [margin];omega

theorem pull (s : 0<p) (l : p≤m) (b : d≤a-32)
    (w : ∀u≤t,∃v,Base (run x u) a v)
    (h : Tile (run x t) d (a+margin m t) p) : Tile x (d-↑t) a p := by
  induction t generalizing d with
  | zero => simpa [run,margin] using h
  | succ t ih =>
    obtain ⟨v,g⟩ := w (t+1) (by omega)
    rw [run] at g
    rw [run,margin] at h
    rw [show d-↑(t+1:Nat)=d-1-↑t by omega]
    have r := room (m:=m) (by omega) t
    apply ih (by omega) (fun u l => w u (by omega))
    apply fixed s g b (by omega)
    exact fun i f k => h i f (by omega)

end Rule30.TrackFront.Wake
