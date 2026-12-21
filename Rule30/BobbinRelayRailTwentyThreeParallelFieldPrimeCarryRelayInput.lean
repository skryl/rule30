import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySetup

/-!
Weighted formulas determine the command address. The aligner adds a
program-dependent multiple of 36 and returns the full input marker.
No formula result participates in setting up the command stream.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Start
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Positive (Plan Pin)

variable {α : Type}

def pad (u : Tally.Program α) := (5*(29+Tally.fee (Tally.code u)))%36
def base (u : Tally.Program α) := 29+Tally.fee (Tally.code u)+7*pad u
def count (a : α → Bool) (u : Tally.Program α) := base u+Tally.total a u
def wall (u : Tally.Program α) := 36+Tally.width (Tally.code u)+116*pad u+480
def left (u : Tally.Program α) (p : Plan α) := wall u+744*(base u/18+p.length)

def lookup (p : Plan α) (j : Nat) := p[j]?.getD Pin.z
def pin (u : Tally.Program α) (p : Plan α) (i : Nat) :=
  if i<base u/18 then Pin.z else lookup p (i-base u/18)

def data (a : α → Bool) (u : Tally.Program α) (p : Plan α) : Tape :=
  fun i => Positive.load a (pin u p i)

def seed (a : α → Bool) (u : Tally.Program α) (p : Plan α) :=
  Setup.seed a u (pad u) (stream (data a u p) 0)

def board (a : α → Bool) (u : Tally.Program α) (p : Plan α) :=
  RingScan.row (steps (seed a u p) 2)

theorem room (u : Tally.Program α) : 2≤wall u := by unfold wall;omega

theorem fixed (u : Tally.Program α) :
    base u%36=0 ∧ 36≤base u := by
  unfold base pad
  omega

theorem align (a : α → Bool) (u : Tally.Program α) :
    count a u/18=base u/18+Tally.total a u/18 ∧
    count a u%18=Tally.total a u%18 ∧
    parity (count a u/18)=parity (Tally.total a u/18) := by
  have e := fixed u
  unfold count parity
  have t : (base u+Tally.total a u)/18%2=Tally.total a u/18%2 := by omega
  rw [t]
  exact ⟨by omega,by omega,rfl⟩

theorem selected (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    data a u p (count a u/18+j)=Positive.load a (lookup p (Tally.total a u/18+j)) := by
  rw [data,pin,(align a u).1,if_neg (by omega),show
    base u/18+Tally.total a u/18+j-base u/18=Tally.total a u/18+j by omega]

theorem outside (a : α → Bool) (u : Tally.Program α) (p : Plan α) (i : Nat)
    (h : base u/18+p.length≤i) : data a u p i=false := by
  rw [data,pin,if_neg (by omega),lookup,List.getElem?_eq_none (by omega)]
  rfl

theorem budget (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    wall u≤4576+12940*Tally.work u ∧
    count a u≤274+763*Tally.work u ∧
    left u p≤15901+44436*Tally.work u+744*p.length := by
  have h := Tally.estimates u
  have s := Tally.bounded a u
  unfold left wall count base pad
  omega

theorem raw (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Waiting (seed a u p) (wall u) (count a u) false (data a u p) 0 := by
  obtain ⟨h,m,d⟩ := Setup.launch a u (pad u) (stream (data a u p) 0)
  exact ⟨h,m,d⟩

def origin (a : α → Bool) (u : Tally.Program α) := tick (count a u)-2
def site (a : α → Bool) (u : Tally.Program α) : Int := 12*↑(Tally.total a u%18:Nat)-↑(wall u)-2

theorem date (a : α → Bool) (u : Tally.Program α) :
    2+origin a u=tick (count a u) ∧
    (origin a u:Int)-↑(ray (wall u) (count a u))=site a u := by
  have d := fixed u
  have h := (align a u).2.1
  unfold origin tick ray site
  have k : 36≤count a u := by unfold count;omega
  omega

theorem arrive (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Ready (steps (seed a u p) (2+origin a u)) (ray (wall u) (count a u))
      (parity (Tally.total a u/18)) (data a u p) (count a u/18) := by
  rw [(date a u).1,←(align a u).2.2]
  exact Waiting.arrive (room u) (raw a u p)

end Field.Pair.Prime.SixPulse.Command.Start

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
