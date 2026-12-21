import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseWaveBoard
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseOrbit

/-!
One formula bit passes through a single raw cell and then every
receiver in a fixed infinite band. Exchanging that cell once reverses
every subsequent marker at the same ticks and sites.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Wave


open Rule30.Pulse.Five (Formula)

variable {α : Type} {v : Nat → Row} {z : Int}

structure Seen (v : Nat → Row) (t : Nat) (z : Int) (b : Bool) : Prop where
  marker : View v t z (mark b)
  low : v t z=(!b)
  high : v (t+1) (z+1)=b

theorem Active.record (hn : 2≤n) (h : Active x n b d) (f : Frames v (t+1) x)
    (e : (↑t:Int)-↑n+2=z) (j : Nat) :
    Seen v (t+27*(j+1)) (z-1-14*↑(j+1:Nat)) d := by
  have p := (h.send hn).many (by omega) j
  have q := ((f.next 26).next (27*j))
  rw [show t+1+26+27*j=t+27*(j+1) by omega] at q
  have r := (q.view (by omega : 2≤n+41+41*j) _).mpr p.payload
  rw [show (↑(t+27*(j+1):Nat):Int)-↑(n+41+41*j:Nat)+1=z-1-14*↑(j+1:Nat) by omega] at r
  rw [show n+41+41*j=n+40+41*j+1 by omega] at p
  refine ⟨r,?_,?_⟩
  · rw [show z-1-14*↑(j+1:Nat)=↑(t+27*(j+1):Nat)-↑(n+40+41*j:Nat) by omega]
    exact (q 0 _).trans p.read.1
  rw [show z-1-14*↑(j+1:Nat)+1=↑(t+27*(j+1)+1:Nat)-↑(n+40+41*j:Nat) by omega]
  exact (q 1 _).trans p.read.2

theorem strobe (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    let v := Rule30.run (board a u r)
    let t := Initial.start a u r
    let z := Initial.site a u r
    v t z=r.eval a ∧ v t (z-1)=false ∧ v (t+1) (z-1)=r.eval a := by
  intro v t z
  have h := atGap (enter a u r).1
  have g := active a u r
  have l : (↑t:Int)-↑(Initial.ray u r)=z := rfl
  have e : Frames v t (steps (initial a u r) t) := natural _ _
  refine ⟨?_,?_,?_⟩
  · rw [←l];exact (e 0 _).trans h.1
  · rw [show z-1=↑t-↑(Initial.ray u r+1:Nat) by omega];exact (e 0 _).trans h.2.1
  rw [show z-1=↑(t+1:Nat)-↑(Initial.ray u r+2:Nat) by omega]
  exact (e 1 _).trans g.control

theorem run (a : α → Bool) (u : Tally.Program α) (r : Formula α) (j : Nat) :
    Seen (Rule30.run (board a u r)) (Initial.start a u r+27*(j+1))
      (Initial.site a u r-1-14*↑(j+1:Nat)) (r.eval a) :=
  (active a u r).record (by omega) (natural _ _) (by unfold Initial.site;omega) j

theorem force (a : α → Bool) (u : Tally.Program α) (r : Formula α) (j : Nat) (b : Bool) :
    Seen (changed (Rule30.run (board a u r)) (Initial.start a u r+1) (Initial.site a u r-1) b)
      (Initial.start a u r+27*(j+1)) (Initial.site a u r-1-14*↑(j+1:Nat)) b := by
  have l : 10≤Initial.ray u r+2 := by unfold Initial.ray;omega
  have e := Command.edit (initial a u r) (Initial.start a u r+1) (Initial.ray u r+2-10) b
  rw [show (↑(Initial.start a u r+1:Nat):Int)-↑(Initial.ray u r+2-10+10:Nat)=Initial.site a u r-1 by
    unfold Initial.site;omega] at e
  exact ((active a u r).edit l b).record (by omega) e (by unfold Initial.site;omega) j

theorem reversal (a : α → Bool) (u : Tally.Program α) (r : Formula α) (j : Nat) :
    let v := Rule30.run (board a u r)
    let t := Initial.start a u r
    let z := Initial.site a u r
    let w := changed v (t+1) (z-1) (!v (t+1) (z-1))
    let T := t+27*(j+1)
    let Z := z-1-14*↑(j+1:Nat)
    w T Z=(!v T Z) ∧ w (T+1) (Z+1)=(!v (T+1) (Z+1)) := by
  dsimp only
  rw [(strobe a u r).2.2,(force a u r j _).low,(force a u r j _).high,
      (run a u r j).low,(run a u r j).high]
  exact ⟨rfl,rfl⟩

end Wave
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
