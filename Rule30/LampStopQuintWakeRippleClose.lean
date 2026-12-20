import Rule30.LampStopQuintWakeMeetFirst

/-!
An already prepared stationary detector survives a change of time
origin by whole periods. Before that time the true and false histories
are identical on its incoming boundary. This lets a later causal test
use the very same installed detector.
-/
namespace Rule30.LampStop.Quint.Wake.Meet.Filter.Shift
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under rewind)
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

variable {x : Row} {c : Bool} {T t k : Nat} {j : Int}

theorem before (h : AtPort x T c) (l : t<T) (u : j≤0) :
    run x t j=sample T t j := by
  rw [sample,if_pos l]
  apply westEq h.west _ u
  intro v a
  rw [h.clock _ (by omega),silentBeat]

theorem observation (h : AtPort x T c) (l : t<T) :
    Strip (frame (close T x) t) (-↑(cutoff T)) 2 (drive T t) := by
  intro i e
  rw [frame,front (by omega),before h l (by unfold cutoff;omega),drive]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [show -↑(cutoff T)+↑(0:Nat)+(↑t:Int)=↑t-↑(cutoff T) by omega]
    exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  rw [show -↑(cutoff T)+↑(1:Nat)+(↑t:Int)=↑t-↑(cutoff T)+1 by omega]
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem sampleAt (l : k≤T) (a : k%12=0) (v : Nat) (i : Int) :
    sample T (k+v) i=sample (T-k) v i := by
  rw [sample,sample]
  by_cases q : v<T-k
  · rw [if_pos (by omega),if_pos q,tileField,←Beat.Switch.runBlank,←run_add,
      Beat.Switch.runBlank,←run_add,Beat.Switch.runBlank,Beat.Switch.field,Beat.Switch.field,
      ←Beat.Switch.cycle (4+(k+v)),←Beat.Switch.cycle (4+v),
      show (4+(k+v))%12=(4+v)%12 by omega]
  rw [if_neg (by omega),if_neg q,show k+v-T=v-(T-k) by omega]

theorem driveAt (l : k≤T) (a : k%12=0) (v : Nat) :
    drive T (k+v)=drive (T-k) v := by
  simp only [drive,sampleAt l a v,show ((↑(k+v:Nat):Int)-↑(cutoff T))=
      ↑v-↑(cutoff (T-k)) by unfold cutoff;omega]

theorem late (l : k≤T) (a : k%12=0) (u v : Nat) (y : Nat → Bool) :
    rewind (drive T) (k+u) v y=rewind (drive (T-k)) u v y := by
  induction v generalizing u with
  | zero => rfl
  | succ v ih =>
    funext r
    rw [rewind,rewind,driveAt l a,Nat.add_assoc,ih]

theorem earlier (h : AtPort x T c) (l : k≤T) (u : Nat) (e : k+u=cutoff T)
    (i : Nat) :
    frame (close T x) k (-↑(cutoff T)-↑i-1)=
      rewind (drive T) k u (fun r => Beat.Gate.wall (0-↑r-1)) i := by
  induction k generalizing u i with
  | zero =>
    rw [frame,Int.natCast_zero,Int.add_zero,run,close,if_pos (by omega),under,
      show ((0:Int)-↑(cutoff T)-(-↑(cutoff T)-↑i-1)-1).toNat=i by omega,show u=cutoff T by omega]
  | succ k ih =>
    exact HiddenTile.Restart.recover (observation h (t:=k) (by omega))
      (y:=rewind (drive T) (k+1) u (fun r => Beat.Gate.wall (0-↑r-1)))
      (ih (by omega) (u+1) (by omega)) i

theorem resume (h : AtPort x T c) (l : k≤T) (a : k%12=0) :
    run (close T x) k=close (T-k) (run x k) := by
  funext z
  by_cases v : z < -↑(cutoff (T-k))
  · let i := (0-↑(cutoff (T-k))-z-1).toNat
    have r := earlier h l (cutoff (T-k)) (by unfold cutoff;omega) i
    have f : rewind (drive T) k (cutoff (T-k)) (fun r => Beat.Gate.wall (0-↑r-1))=
        rewind (drive (T-k)) 0 (cutoff (T-k)) (fun r => Beat.Gate.wall (0-↑r-1)) :=
      late l a 0 _ _
    rw [frame,f,show -↑(cutoff T)-↑i-1+(↑k:Int)=z by unfold i cutoff at *;omega] at r
    rw [r]
    exact (if_pos v).symm
  rw [front (by unfold cutoff at *;omega),close,if_neg v]

/-- Ten ticks after an intervention to the east, even the full
    western closure is exactly the one prepared at the start. -/
theorem changed (h : AtPort x T c) (l : t+10≤T) (a : (t+10)%12=0) (e : 10<j) :
    run (flip (run (close T x) t) j) 10=close (T-(t+10)) (run (flip (run x t) j) 10) := by
  funext z
  by_cases u : z< -↑(cutoff (T-(t+10)))
  · have g : ∀i<j,flip (run (close T x) t) j i=run (close T x) t i := by
      intro i s
      rw [flip,decide_eq_false (by omega),Bool.xor_false]
    rw [sameWest j g _ _ (by omega),←run_add,resume h l a,close,close,if_pos u,if_pos u]
  rw [close,if_neg u]
  apply light_cone
  intro i s _
  rw [flip,flip,front (by unfold cutoff at *;omega)]

end Rule30.LampStop.Quint.Wake.Meet.Filter.Shift
