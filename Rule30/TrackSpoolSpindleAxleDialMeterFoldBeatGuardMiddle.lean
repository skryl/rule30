import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardApproach

/-!
From the nominal time to the normalized trit there are 102 ticks.
The eastern half of the probe excludes its marker for 66 ticks.
The western half then suffices up to normalization.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open Packet (Has evolve agree)
open Weighted (chunk)
open Zero (Pending)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4800

instance (w d e : Nat) : Decidable (differs w d e) := by unfold differs;infer_instance

def inside (r : Nat) := history 49 clock 0x2a2deb43f252 r

theorem ends : agree 49 Port.seed (inside 102)=true := by decide +kernel
theorem inner : ∀r : Fin 102,66≤r.val → differs (inside r.val) (101-r.val) 0 := by decide +kernel
theorem dormant : ∀r : Fin 66,
    differs (evolve (Drive.stock (r.val/12)) (r.val%12)) (66-r.val) 14 := by decide +kernel
theorem active : ∀v : Bool,∀r : Fin 66,12*v.toNat≤r.val →
    let t := r.val-12*v.toNat
    let u := chunk 160 (Drive.front v) (t/3)
    80-r.val+2*(t%3)≤u.1 ∧ differs (evolve u.2 (t%3)) (66-r.val) 14 := by decide +kernel

variable {x y : Row} {j : Int} {n k : Nat} {v : Bool}

theorem firstHalf (h : At x j n v) (l : k<66) :
    Quiet (frame x k) (j-92-↑k) := by
  by_cases a : k<wait n v
  · have g := Dial.advance (b:=80-k) (h.bank (k:=k/12) (by omega)) (k%12) (by omega)
    rw [←Ruler.add,show 12*(k/12)+k%12=k by omega] at g
    exact mismatch (d:=66-k) (e:=14) g (by omega) (by omega) (by omega) (dormant ⟨k,l⟩)
  have z : n=0 := by unfold wait at a;omega
  subst n
  let t := k-12*v.toNat
  have r : 12*v.toNat≤k := by unfold wait at a;omega
  obtain ⟨p,q⟩ := active v ⟨k,l⟩ r
  have u := Dial.advance (b:=80-k) (clip h.enter (t/3)
    (by dsimp at p; unfold t; omega)) (t%3) p
  rw [←Ruler.add,←Ruler.add,show 12*v.toNat+(3*(t/3)+t%3)=k by unfold t;omega] at u
  exact mismatch (d:=66-k) (e:=14) u (by omega) (by omega) (by omega) q

theorem side (h : At x j n v)
    (w : Below x (Drive.target (Port.target j y) j) (j-24)) :
    Has (frame x 102) (j-193) 49 Port.seed ∧
      Below (frame x 102) (Zero.rewind Port.drive (j-193) 42 y) (j-193) := by
  have u : Below (frame x 102) (Port.target j y) (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i d
      rw [w _ (by omega),Drive.target,if_pos d]
    exact fun _ r=>h.drive (by unfold poll;omega)
  constructor
  · intro i d
    rw [u _ (by omega),Port.target,if_neg (by omega),show (j-193+↑i-(j-193)).toNat=i by omega]
  intro i d
  rw [u _ (by omega),Port.target,if_pos d]

theorem middle (h : At x j n v)
    (w : Below x (Drive.target (Port.target j y) j) (j-24)) (l : k<102) :
    Quiet (frame x k) (j-92-↑k) := by
  by_cases p : k<66
  · exact firstHalf h p
  have g := (side h w).1
  have u := back (k:=k) (c:=clock) (s:=0x2a2deb43f252) (g.replace (Nat.le_refl _) ends)
    (by
      intro r t
      rw [show j-193+↑(49:Nat)=j-144 by omega]
      exact h.drive (by unfold poll;omega)) (by omega)
  exact mismatch (d:=101-k) (e:=0) u (by omega) (by omega) (by omega)
    (inner ⟨k,l⟩ (by dsimp;omega))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
