import Rule30.DoubleTapeProbeBeamRun

/-! The physical head path. Its speed is zero or one cell east
on every ordinary tick, including search pauses. Consecutive
instructions join at the same physical location. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

variable {Q : Type} {s : Sensor Q} {c : Two.Config Q} {B t : Nat}

def site (s : Sensor Q) (t : Nat) (i : Two.Instr Q) (u : Nat) :=
  rayAt (scale s) s.west (distance s t i) (u-256*lead s i)+↑(256*t+u)

theorem site.start (s : Sensor Q) (t : Nat) (i : Two.Instr Q) :
    site s t i 0=ray s.west+↑(256*t) := by
  simp [site,rayAt]

theorem site.speed (s : Sensor Q) (t : Nat) (i : Two.Instr Q) (u : Nat) :
    site s t i (u+1)=site s t i u ∨ site s t i (u+1)=site s t i u+1 := by
  unfold site
  by_cases e : u<256*lead s i
  · rw [Nat.sub_eq_zero_of_le e,Nat.sub_eq_zero_of_le (Nat.le_of_lt e)]
    omega
  have q := place.speed (scale s) s.west (distance s t i) (u-256*lead s i)
  rw [show u+1-256*lead s i=u-256*lead s i+1 by omega]
  unfold place at q
  omega

theorem site.live (s : Sensor Q) (t : Nat) (i : Two.Instr Q) (u : Nat) :
    let j := 256*lead s i+u
    incoming s t i (distance s t i) u=run (init true).cells (256*t+j) (site s t i j) := by
  dsimp only [incoming]
  rw [bitAt.run,site,place,show 256*lead s i+u-256*lead s i=u by omega,
    show 256*(t+lead s i)+u=256*t+(256*lead s i+u) by omega]
  congr 1
  omega

theorem site.stop (r : Ready s t c B) (i : Two.Instr Q) :
    let a := dispatch s t i
    site s t i (256*a.2)=ray a.1.west+↑(256*(t+a.2)) := by
  let h := distance s t i
  have e := distance.correct r.depth t i
  have u := response.room s i (incoming s t i h)
  rw [incoming,seek.correct _ e] at u
  change 256*lead s i+contact (scale s) h≤256*(dispatch s t i).2 at u
  have l : ticks (scale s)*h≤256*(dispatch s t i).2-256*lead s i := by
    rw [contact,Nat.mul_succ] at u
    omega
  dsimp only
  rw [site,rayAt.stays _ l,(dispatch.bounds r i).1,Nat.mul_add]

theorem continuous (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let s := observer p c n
    let y := observer p c (n+1)
    let t := date p c n
    let u := date p c (n+1)
    site s t (p s.state.pc) (256*(u-t))=site y u (p y.state.pc) 0 := by
  let s := observer p c n
  let t := date p c n
  let i := p s.state.pc
  have e : date p c (n+1)=t+(dispatch s t i).2 := rfl
  dsimp only
  rw [e,show t+(dispatch s t i).2-date p c n=(dispatch s t i).2 by
    change t+(dispatch s t i).2-t=_
    omega,site.start]
  exact site.stop (invariant p c n) i

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
