import Rule30.DoubleTapeProbeDriveLoop
import Rule30.TransitFrontRegister

/-! The same two one-site-selectable seeds have a continuing
sequence of physical carry layers below the signed register.
All addresses are computed from the actual Rule 30 process. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
open Ruler
set_option Elab.async false

def seed (m : Mode) (b : Bool) := install m b 0 (fun _ => false)
def block (m : Mode) := period m*8
def cycle (m : Mode) (k : Nat) := block m*2^k
def ray (d : Nat) := (-7:Int)-(d:Int)
def limit (m : Mode) (k : Nat) := 2*cycle m k-1
def profile (m : Mode) (b : Bool) (k d : Nat) :=
  frame (seed m b) (cycle m k) (ray d)
def depth (m : Mode) (b : Bool) (k : Nat) :=
  Odometer.first (profile m b k) (limit m k)
def point (m : Mode) (b : Bool) (k : Nat) := ray (depth m b k)

variable {m : Mode} {b : Bool} {k n : Nat}

theorem seed.ready (m : Mode) (b : Bool) : Ready (seed m b) m b 0 := install.ready m b 0 (fun _ => false)

theorem seed.single (m : Mode) (j : Int) : seed m false j≠seed m true j ↔ j= -1 := by
  have eq : request (seed m true) false=seed m false := by
    funext i
    by_cases l : i< -6
    · rw [request,if_neg (by omega),seed,install,if_pos l,seed,install,if_pos l]
    have r := ((seed.ready m true).select false) (i+6).toNat
    rw [show (-6:Int)+↑(i+6).toNat=i by omega] at r
    rw [r,seed,install,if_neg l]
  rw [←eq]
  exact (seed.ready m true).single _

theorem seed.edge (m : Mode) (b : Bool) : Center.Edge (seed m b) (-6) := by
  refine ⟨((seed.ready m b) 0).trans ?_,?_⟩
  · exact (show ∀ m b, (input m b 0).testBit 0=true by decide +kernel) m b
  intro j l
  rw [seed,install,if_pos l]

theorem seed.again (m : Mode) (b : Bool) (n : Nat) :
    Ready (frame (seed m b) (block m*n)) m b 0 := by
  rw [block,Nat.mul_assoc]
  by_cases s : m=alternate
  · subst m
    rw [show 8*n=2*(4*n) by omega]
    exact ((seed.ready alternate b).back (4*n)).1
  have h := (seed.ready m b).successive s (8*n)
  have e : after b 0 (8*n)=0 := by
    apply Fin.ext
    cases b <;> simp [after] <;> omega
  rw [e] at h
  exact h

theorem cycle.positive (m : Mode) (k : Nat) : 0<cycle m k := by
  apply Nat.mul_pos _ (Nat.two_pow_pos _)
  unfold block period
  split <;> decide

theorem profile.final (m : Mode) (b : Bool) (k : Nat) :
    profile m b k (limit m k)=true := by
  have e := ((seed.edge m b).after (cycle m k)).1
  have t := cycle.positive m k
  rw [profile,frame,ray,limit,show (-7:Int)-↑(2*cycle m k-1:Nat)+↑(cycle m k)=
       -6-↑(cycle m k) by omega]
  exact e

theorem point.west (m : Mode) (b : Bool) (k : Nat) : point m b k≤ -7 := by
  unfold point ray
  omega

theorem carries (m : Mode) (b : Bool) : Transit.Front.Rays (seed m b) (block m) (point m b) := by
  intro k
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (profile m b k) (limit m k)
  constructor
  · intro d
    rw [(seed.edge m b).2 _ (by have := point.west m b k;omega)] at d
    change profile m b k (depth m b k)=false at d
    rw [show depth m b k=limit m k from last d,profile.final] at d
    contradiction
  intro j hi
  by_cases l : -6≤j
  · have q := (seed.again m b (2^k)) (j+6).toNat
    have f := (seed.ready m b) (j+6).toNat
    rw [show (-6:Int)+↑(j+6).toNat=j by omega] at q f
    exact q.trans f.symm
  have g := prior (-7-j).toNat (by unfold point ray depth at hi;omega)
  rw [(seed.edge m b).2 j (by omega)]
  simpa only [profile,Odometer.blank,cycle,show ray (-7-j).toNat=j by unfold ray;omega] using g

theorem driver (m : Mode) (b : Bool) :
    Supply.Driver (seed m b) (block m) (point m b) :=
  ⟨carries m b,fun k => (seed.edge m b).2 _ (by have := point.west m b k;omega)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
