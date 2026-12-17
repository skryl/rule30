import Rule30.TrackRideAlarm

/-! Eleven ticks reconfigure the background into the advancing
register. The 55-bit perturbation of the 101-periodic half-line is
independent of every input bit. -/
namespace Rule30.TrackRide
open TrackGraft (cycle)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def stock (n : Nat) :=
  if n<55 then (0x7b2e72d384a48:Nat).testBit n else cycle (n+198)

def front (x : Row) (t n : Nat) := run x t (10-↑t-↑n)
def roll : Nat → Nat
  | u => (u >>> 2) ^^^ ((u >>> 1) ||| u)
def packet : Nat → Nat
  | 0 => 0x96bd287b2e72d384a48
  | t+1 => roll (packet t)

variable {x : Row}

theorem future (x : Row) (t n : Nat) : front x (t+1) n=
    localRule (front x t (n+2)) (front x t (n+1)) (front x t n) := by
  unfold front
  rw [run,step]
  congr 2 <;> omega

theorem western (e : front x 0=stock) (t n : Nat) (l : t≤11) (r : 55≤n) :
    front x t n=cycle (n+198-9*t) := by
  induction t generalizing n with
  | zero => rw [e,stock,if_neg (by omega)];rfl
  | succ t ih =>
    rw [future,ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) r]
    let m := n+198-9*(t+1)
    rw [show n+2+198-9*t=m+11 by unfold m;omega,
       show n+1+198-9*t=m+10 by unfold m;omega,show n+198-9*t=m+9 by unfold m;omega,
       TrackGraft.difference,localRule,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem short (e : front x 0=stock) (t n : Nat) (l : n+2*t<77) :
    front x t n=(packet t).testBit n := by
  induction t generalizing n with
  | zero =>
    rw [e]
    exact (show ∀i : Fin 77,stock i.val=(packet 0).testBit i.val by decide +kernel) ⟨n,by omega⟩
  | succ t ih =>
    rw [future,ih _ (by omega),ih _ (by omega),ih _ (by omega),packet,roll,
       Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
       Nat.add_comm 2 n,Nat.add_comm 1 n]
    rfl

theorem supplied (e : front x 0=stock) : RightMemory.Left (run x 11) (-3) 0 := by
  intro n
  have t : front x 11 (n+2)=cycle (n+2+99) := by
    by_cases l : 55≤n+2
    · rw [western e 11 _ (by decide) l,show n+2+198-9*11=n+2+99 by omega]
    rw [short e 11 _ (by omega)]
    exact (show ∀i : Fin 55,(packet 11).testBit i.val=cycle (i.val+99) by decide +kernel)
      ⟨n+2,by omega⟩
  rw [front,show (10:Int)-↑(11:Nat)-↑(n+2:Nat)=-3-↑n by omega,
    show n+2+99=n+101 by omega,cycle,Marker.periodic] at t
  exact t

end Rule30.TrackRide
