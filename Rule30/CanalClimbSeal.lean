import Rule30.CanalClimbTransfer
import Rule30.CanalClimbSupply

/-! After the last repair the next 41 cells remain blank. A high
at the following site sends regardless of every cell farther east.
An entirely blank continuation closes a permanent lock. -/
namespace Rule30.CanalClimb.Return
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

def base := (stage 0).word
def send := base ||| (1 <<< 134)

variable {x : Row} {d : Int}

theorem high (a : Lower x d 0) (f : Has x (d+1) 135 send) :
    trace x d 0 349 ∧ Pulse (run x 349) d := by
  have u : initial.holds x d := ⟨32,by decide,f⟩
  have g := verified a u crossed
  rw [size] at g
  exact ⟨g.1,g.1.2.phase (by decide),g.2⟩

private def latch (_ z : Nat) := agree 52 z 0x34f64c7e4ea38

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem shut (d : Int) :
    trace (lay d 0 base) d 0 307 ∧
    Locked (run (lay d 0 base) 307) (d+41) 7 := by
  have s : inspect latch 307 0 base=true := by decide +kernel
  obtain ⟨a,y,e,r⟩ := inspected s d
  have g : Has (run (lay d 0 base) 307) (d+1) 52 y := by
    rw [r]; exact fun i _ => (upper _ _ _ _).symm
  have f := g.replace (m:=52) (b:=0x34f64c7e4ea38) (Nat.le_refl 52) e
  have u : Lower (run (lay d 0 base) 307) d (7+1) := a.2.phase (by decide)
  have b : ∀ i : Fin 41, (0x34f64c7e4ea38:Nat).testBit i.val=ground 7 (40-i.val) :=
    by decide +kernel
  refine ⟨a,?_,0x1a7,by decide,?_⟩
  · have l := (MovingLink.Course.extend (p:=7) 1 u).mpr
    rw [show d+41*↑(1:Nat)=d+41 by omega] at l
    exact l (fun i => (f i.val (by omega)).symm.trans (b i))
  intro i hi
  have v : ∀ k : Fin 11,
      (0x1a7:Nat).testBit k.val=(0x34f64c7e4ea38:Nat).testBit (41+k.val) := by decide +kernel
  rw [v ⟨i,hi⟩,f _ (by dsimp;omega)]
  dsimp
  congr 1
  omega

theorem low (d : Int) : Off (lay d 0 base) d := by
  obtain ⟨l,r⟩ := shut d
  apply l.off
  intro i t
  have h := r.forever (i+1) t
  rwa [show d+41-41*↑(i+1:Nat)=d-41*↑i by omega] at h

end Rule30.CanalClimb.Return
