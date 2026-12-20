import Rule30.GridRevisitPhaseForkWakeLoop

/-!
A single periodic background supplies every pass. A finite first-
request tape chooses the initial data and delay, independently.
At the intermediate ports the phase, arrival time and 33-cell word
are independent of that data. The next cell still determines the
subsequent register and every later copy of the bit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)
open Fetch (Idle Signal)

def band (p : Nat) (n : Nat) :=
  if n<3261 then (slab false p).testBit (3260-n)
  else (slab true (p+10)).testBit (5110-n)
def stock (i : Int) :=
  let n := (-1-i).toNat
  band (24+31*(n/5111)) (n%5111)
def machine (q w : Bits) := launch 0 stock q w
def ray (n : Nat) : Int := -5111*↑n-3261
def time (k n : Nat) := 14264+9180*k+3845*n

theorem periodic (i : Int) (l : i<0) : stock (i-173774)=stock i := by
  dsimp only [stock,band,slab]
  rw [show (-1-(i-173774)).toNat%5111=(-1-i).toNat%5111 by omega,
    show (24+31*((-1-(i-173774)).toNat/5111))%34=
      (24+31*((-1-i).toNat/5111))%34 by omega,
    show (24+31*((-1-(i-173774)).toNat/5111)+10)%34=
      (24+31*((-1-i).toNat/5111)+10)%34 by omega]

theorem left (q w : Bits) (i : Int) (l : i<0) : machine q w i=stock i :=
  Fork.west _ _ _ _ _ l

theorem right (q w : Bits) (m : Nat) (h : ∀i,m≤i → q i=false ∧ w i=false)
    (r : Int) (l : home 0 (m+1)≤r) :
    machine q w r=(record false).testBit ((r-3159).toNat%12226) := by
  simpa [machine] using Fork.east 0 stock q w m h r l

theorem installed (q w : Bits) : Stream (machine q w) 0 24 := by
  intro n
  constructor
  · intro i l
    change i<3261 at l
    rw [show width false=3261 by rfl,left _ _ _ (by omega),stock,
      show (-1-((0:Int)-5111*↑n-↑(3261:Nat)+↑i)).toNat/5111=n by omega,
      show (-1-((0:Int)-5111*↑n-↑(3261:Nat)+↑i)).toNat%5111=3260-i by omega,
      band,if_pos (by omega),show 3260-(3260-i)=i by omega]
  intro i l
  change i<1850 at l
  rw [show width true=1850 by rfl,left _ _ _ (by omega),stock,
    show (-1-((0:Int)-5111*↑n-3261-↑(1850:Nat)+↑i)).toNat/5111=n by omega,
    show (-1-((0:Int)-5111*↑n-3261-↑(1850:Nat)+↑i)).toNat%5111=5110-i by omega,
    band,if_neg (by omega),show 5110-(5110-i)=i by omega]

variable {q : Bits} {k : Nat}

theorem port (w : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    Signal (machine q w) (ray n) (24+31*n+10) (time k n) true ∧
    Ready (frame (machine q w) (time k n)) (ray n) (w k) := by
  have a : Signal (machine q w) 0 24 (11826+9180*k) (w k) := Fork.active _ _ _ h
  have v := (installed q w).port a n
  have g : Stream (machine q w) (0-5111*↑n) (24+31*n) := by
    intro i
    rw [show (0:Int)-5111*↑n-5111*↑i=0-5111*↑(n+i:Nat) by omega,
      show 24+31*n+31*i=24+31*(n+i) by omega]
    exact installed _ _ _
  rw [show time k n=11826+9180*k+3845*n+2438 by unfold time;omega,
    show ray n=0-5111*↑n-3261 by unfold ray;omega]
  exact ⟨((installed _ _ n).enter v).2,g.enter v⟩

theorem orbit (w : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    let x := machine q w
    let t := time k n
    let i := ray n+↑t
    Strip (run x t) i 33 0x1e92b8c32 ∧ run x t (i+33)=w k ∧
    run x (t+3845) (i+33-1266)=w k := by
  dsimp only
  have v := (port w h n).2.1
  have y := (port w h (n+1)).2.1.raw
  rw [frame,show time k (n+1)=time k n+3845 by unfold time;omega,
    show ray (n+1)+33+↑(time k n+3845:Nat)=ray n+↑(time k n)+33-1266 by
      unfold ray;omega] at y
  refine ⟨?_,?_,y⟩
  · intro i l
    rw [show ray n+↑(time k n)+↑i=ray n+↑i+↑(time k n) by omega]
    exact v.common i l
  rw [show ray n+↑(time k n)+33=ray n+33+↑(time k n) by omega]
  exact v.raw

theorem causal (w : Bits) (h : Delay.Latch.First q k) (n m : Nat) (b : Bool) :
    let y := put (frame (machine q w) (time k n)) (ray n+33) b
    let z := frame y (3845*(m+1))
    Strip z (ray (n+(m+1))) 33 0x1e92b8c32 ∧ z (ray (n+(m+1))+33)=b := by
  dsimp only
  have a := ((port w h n).2.return_after_write b m).1
  rw [show ray n-5111*↑(m+1:Nat)=ray (n+(m+1)) by unfold ray;omega] at a
  exact ⟨a.common,a.raw⟩

theorem absent (w : Bits) (h : ∀i,q i=false) (n t : Nat) :
    Border (frame (machine q w) t) (ray n) (24+31*n+10+t) := by
  have a : Idle (machine q w) 0 24 (t+1) := fun i _ => Fork.absent _ _ _ h _
  have s := (installed q w n).1.quiet ((installed q w).chain a n)
  rw [show ray n=0-5111*↑n-3261 by unfold ray;omega]
  exact s t (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake
