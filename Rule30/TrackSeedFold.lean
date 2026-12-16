import Rule30.TrackSeedClock

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

def point (u : Word) (d : Nat) := (pad u:Int)-↑d+↑(d/2)

def Miss (u : Word) (t d : Nat) :=
  run (input u) (t+d/2) (point u d+↑t) ≠ run (input u) (d/2) (point u d)

def EndAt (u : Word) (t d : Nat) := First (Miss u t) 0 d

theorem two (u : Word) (t m : Nat) :
    let x := (pad u:Int)-↑m
    (Miss u t (2*m) ↔ run (input u) (t+m) (x+t)≠run (input u) m x) ∧
    (Miss u t (2*m+1) ↔ run (input u) (t+m) (x-1+t)≠run (input u) m (x-1)) := by
  dsimp only
  rw [Miss,Miss,show point u (2*m)=(pad u:Int)-↑m by unfold point;omega,
    show point u (2*m+1)=(pad u:Int)-↑m-1 by unfold point;omega,
    show 2*m/2=m by omega,show (2*m+1)/2=m by omega]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem localSample (u : Word) (t d : Nat) :
    Miss u t d ↔ run (Ruler.frame (input u) t) (d/2) (point u d) ≠
      run (input u) (d/2) (point u d) := by
  rw [Miss,run_add]
  unfold Ruler.frame
  rw [shifted]

theorem exact (u : Word) (t : Nat) (l : 0<t) : EndAt u t (depth u (level t)) := by
  have g := ruler u t l
  refine ⟨Nat.zero_le _,(localSample ..).mpr (g.after _).1,?_⟩
  intro i _ h m
  exact ((localSample ..).mp m) ((g.after (i/2)).2 _ (by unfold point;omega))

theorem cutoff (u : Word) (t : Nat) (l : 0<t) :
    depth u (level t)/2≤pad u+t := by
  obtain ⟨m,y⟩ := odd _ l
  have z := Nat.mul_le_mul_left (2^(level t)) (show 1≤2*m+1 by omega)
  rw [Nat.mul_one] at z
  have := near u (level t);omega

end Rule30.TrackSeed
