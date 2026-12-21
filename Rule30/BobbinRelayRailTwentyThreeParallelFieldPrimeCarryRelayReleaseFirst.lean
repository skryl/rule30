import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseOrbit

/-!
An external reader can recover the first strobe on a 48-tick grid
fixed before assigning any inputs. Each candidate uses the same ray
and is high exactly until the weighted score is reached.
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

theorem before (h : watch x (n+2) i b) (l : j<i) :
    steps x (date j) (n+1)=true := by
  have y : ∃u,Future x (n+2) (prefixAt j++hot::u) := by
    rw [watch,prefixAt,Crystal.film,List.append_assoc] at h
    change Future x (n+2) (Crystal.film cycle48.reverse (i+8) (tail b)) at h
    rw [show i+8=j+8+(1+(i-j-1)) by omega,←Crystal.film_more,←Crystal.film_more cycle48.reverse 1 (i-j-1) (tail b)] at h
    refine ⟨cycle48.drop 42++Crystal.film cycle48.reverse (i-j-1) (tail b),?_⟩
    rw [prefixAt,Crystal.film,List.append_assoc]
    exact h
  obtain ⟨v,p⟩ := y
  rw [←List.reverse_reverse (prefixAt j)] at p
  have e := (Live.split p).2
  rw [List.length_reverse,length,future_cons,Growth.decode] at e
  have g : ∀r s : Bool,Growth.triple r s=hot → s=true := by decide
  exact g _ _ e.1

namespace Initial
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Positive (Pin)
variable {α : Type} {f : Bool}

def check (u : Tally.Program α) (r : Formula α) (j : Nat) :=
  48*(base (program u r)/4+j)+423

theorem first (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool)
    (j : Nat) (l : j≤Tally.total a u) :
    let t := check u r j
    Rule30.run (board a u r d f) t (↑t-↑(ray u r+1:Nat))=decide (j<Tally.total a u) := by
  intro t
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst j
    rw [decide_eq_false (by omega),show (↑t:Int)-↑(ray u r+1:Nat)=site a u r-1 by
      change (↑(start a u r):Int)-↑(ray u r+1:Nat)=site a u r-1
      unfold site;omega]
    exact (strobe a u r d f).2.1
  rw [decide_eq_true e,board,sample]
  have h := before (n:=ray u r) (j:=base (program u r)/4+j)
    (source a u r d f).1 (by unfold index;omega)
  rw [show date (base (program u r)/4+j)=2+t by unfold date t check;omega,steps_add] at h
  have c : ray u r+1<width (program u r) := by unfold ray width;omega
  exact (Machine.Fixed.tickSame (x:=clip a (program u r) d f)
    (y:=steps (seed a (program u r) d f) 2) (n:=width (program u r))
    (fun _ l => if_pos l) t _ c).trans h

end Initial
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
