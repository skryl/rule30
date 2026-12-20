import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowWiring

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A finite ordinary Rule 30 row with literal data assignments and exact zero reports at every cut.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

def time (p : Program α) := 3636*p.length+13
def port (p : Program α) := 16+5308*p.length+10
def offset (p : Program α) := 1672*p.length+13
def image (a : Bool) (v : Assignment α) (p : Program α) :=
  Rec.concat (steps (install a v p) 2) (port p+1) empty
def seed (a : Bool) (v : Assignment α) (p : Program α) : Row :=
  fun z => RingScan.row (image a v p) (z-↑(offset p))

theorem placement (p : Program α) : port p=time p+offset p := by
  unfold time port offset
  omega

theorem finite (a : Bool) (v : Assignment α) (p : Program α) (z : Int)
    (l : z< -↑(time p) ∨ ↑(offset p)<z) : seed a v p z=false := by
  have e := placement p
  rw [seed,RingScan.row]
  split
  · rfl
  rw [image,Rec.concat,if_neg (by omega)]
  rfl

theorem first (a : Bool) (v : Assignment α) (p : Program α) :
    (initial a).holds (install a v p) 16 ∧
      drop (install a v p) 16=load v p (prefixTape [false] empty) :=
  Machine.Fixed.start 0 a _

private theorem moved (y : Row) (s z : Int) (t : Nat) :
    Rule30.run (fun j => y (j-s)) t z=Rule30.run y t (z-s) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show z-1-s=z-s-1 by omega,show z+1-s=z-s+1 by omega]

theorem transport (a : Bool) (v : Assignment α) (p : Program α) (t n : Nat)
    (l : n≤port p) : Rule30.run (seed a v p) t (↑(offset p)+↑t-↑n)=
      steps (install a v p) (2+t) n := by
  have h : ∀j<port p+1,image a v p j=steps (install a v p) 2 j :=
    fun _ g => if_pos g
  have q := Machine.Fixed.tickSame h t n (by omega)
  rw [←steps_add] at q
  unfold seed
  rw [moved,show (↑(offset p)+↑t-↑n-↑(offset p):Int)=↑t-↑n by omega]
  have g := congrFun (run_eq (image a v p) t) n
  simpa only [atTime,Cascade.frame,Int.zero_add,q] using g

theorem correct (a : Bool) (v : Assignment α) (p : Program α)
    (l : legal v p (initial a)) :
    Rule30.run (seed a v p) (time p) 0=decide ((result v p (initial a)).count=0) := by
  have e := placement p
  have u := transport a v p (time p) (port p) (by omega)
  rw [show (↑(offset p)+↑(time p)-↑(port p):Int)=0 by omega,
    show 2+time p=3636*p.length+15 by unfold time;omega] at u
  rw [u]
  exact terminal v p (initial a) (by decide : 2≤16) (first a v p).1 (first a v p).2 l

def probe (p : Program α) (j : Nat) : Int := ↑(offset p)-1672*↑j-957

theorem sample (a : Bool) (v : Assignment α) (p r : Program α) (c : Inst α)
    (l : legal v p (initial a)) :
    Rule30.run (seed a v (p++c::r)) (3636*p.length+2269) (probe (p++c::r) p.length)=
      decide ((result v p (initial a)).count=0) := by
  have g := first a v (p++c::r)
  have u := transport a v (p++c::r) (3636*p.length+2269) (16+5308*p.length+3210)
    (by unfold port;rw [List.length_append,List.length_cons];omega)
  rw [show (↑(offset (p++c::r))+↑(3636*p.length+2269)-↑(16+5308*p.length+3210):Int)=
      probe (p++c::r) p.length by unfold probe;omega,
    show 2+(3636*p.length+2269)=3636*p.length+2271 by omega] at u
  rw [u]
  exact zero v p r c (initial a) (by decide : 2≤16) g.1 g.2 l

def wiring (p : Program α) (z : Int) :=
  if -↑(time p)≤z ∧ z≤↑(offset p) then keyAt p 16 (↑(offset p)-z).toNat else none

theorem wire (a : Bool) (v v' : Assignment α) (p : Program α) (z : Int) :
    seed a v p z=
      match wiring p z with
      | some k => v k
      | none => seed a v' p z := by
  by_cases l : -↑(time p)≤z ∧ z≤↑(offset p)
  · have g := placement p
    have t : (↑(offset p)-z).toNat<port p+1 := by omega
    rw [wiring,if_pos l,seed,seed,RingScan.row,RingScan.row,if_neg (by omega),
      if_neg (by omega),show -(z-↑(offset p))=↑(offset p)-z by omega,
      image,image,Rec.concat,Rec.concat,if_pos t,if_pos t]
    exact firstBits a v v' p _
  have q : z< -↑(time p) ∨ ↑(offset p)<z := by omega
  rw [wiring,if_neg l,finite a v p z q,finite a v' p z q]

theorem pointwise (a : Bool) (p : Program α) (z : Int) :
    (∃b : Bool, ∀v,seed a v p z=b) ∨ ∃key : α, ∀v,seed a v p z=v key := by
  have h (v : Assignment α) := wire a v (fun _ => false) p z
  cases g : wiring p z with
  | none => exact Or.inl ⟨_,fun v => by simpa only [g] using h v⟩
  | some k => exact Or.inr ⟨k,fun v => by simpa only [g] using h v⟩

def site (p : Program α) (j : Nat) : Int := ↑(offset p)-↑(16+5308*j+985)

theorem named (p : Program α) (j : Nat) (h : j<p.length) :
    wiring p (site p j)=some p[j].key := by
  have u := placement p
  unfold port at u
  rw [wiring,site,if_pos (by omega),
    show (↑(offset p)-(↑(offset p)-↑(16+5308*j+985)):Int).toNat=16+5308*j+985 by omega]
  exact indexed p 16 j h

theorem unsigned (a : Bool) (v : Assignment α) (p : Program α)
    (j : Nat) (h : j<p.length) :
    seed a v p (site p j)=v p[j].key := by
  simpa only [named p j h] using wire a v v p (site p j)

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
