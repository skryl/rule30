import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagStem

/-!
Count weighted formulas and individual literals. Five pulses per unit
make every positive result enter the same branch of the saturating
test. The compiler uses only the shape of the program and raw literals.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Flag
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Rule30.Complexity
open Positive (Plan Pin)

variable {α : Type}

def magnify (u : Tally.Program α) : Tally.Program α := u.map fun t => (t.1,5*t.2)

theorem scale (a : α → Bool) (u : Tally.Program α) :
    Tally.total a (magnify u)=5*Tally.total a u := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    have h : Tally.score a (t.1,5*t.2)=5*Tally.score a t := by
      unfold Tally.score
      split <;> rfl
    change Tally.score a (t.1,5*t.2)+Tally.total a (magnify u)=
      5*(Tally.score a t+Tally.total a u)
    rw [h,ih,Nat.mul_add]

theorem cost (u : Tally.Program α) : Tally.work (magnify u)≤5*Tally.work u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons t u ih =>
    simp only [Tally.work,Tally.gates,Tally.capacity,magnify,List.map_cons,List.sum_cons] at *
    have h := Nat.zero_le ((4:Nat)^Rule30.Two.Barrington.rank t.1)
    omega

def bits (a : α → Bool) (p : Plan α) := p.map (Positive.load a)
def score (a : α → Bool) (u : Tally.Program α) (p : Plan α) :=
  Tally.total a u+amount (bits a p)

def age (u : Tally.Program α) (p : Plan α) := Stem.fee (magnify u)+31*p.length
def boundary (u : Tally.Program α) (p : Plan α) := Stem.width (magnify u)+578*p.length

def source (a : α → Bool) (u : Tally.Program α) (p : Plan α) (s : Tape) :=
  Stem.feed a (magnify u) (tape (cards (bits a p)) s)

theorem depth (u : Tally.Program α) (p : Plan α) : 1≤age u p := by
  unfold age Stem.fee
  omega

theorem room (u : Tally.Program α) (p : Plan α) : 2≤boundary u p := by
  unfold boundary Stem.width
  omega

theorem shape (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Prefix (source a u p) (boundary u p) := by
  have h := (Stem.shape a (magnify u)).thenDo (tiles (cards (bits a p)))
  rw [width,bits,List.length_map] at h
  exact h

theorem launch (a : α → Bool) (u : Tally.Program α) (p : Plan α) (s : Tape) :
    Weight.State (source a u p s) (boundary u p) (age u p+5*score a u p) 2 := by
  have w := Stem.shape a (magnify u)
  have n : 2≤Stem.width (magnify u) := by unfold Stem.width;omega
  have e := issue (bits a p) n (Stem.init a (magnify u) _) (w.endAt (tape (cards (bits a p)) s))
  rw [scale,show (bits a p).length=p.length by rw [bits,List.length_map]] at e
  rw [age,score,show Stem.fee (magnify u)+31*p.length+
    5*(Tally.total a u+amount (bits a p))=
    Stem.fee (magnify u)+5*Tally.total a u+31*p.length+5*amount (bits a p) by omega]
  exact e.1

theorem lead (a : α → Bool) (u : Tally.Program α) (p : Plan α) (s : Tape) :
    drop (steps (source a u p s) 2) (Stem.width (magnify u))=
      Switch.load (cards (bits a p)) (fillTrace Switch.two s) := by
  have g : 1≤Stem.fee (magnify u)+Tally.total a (magnify u) := by unfold Stem.fee;omega
  rw [source,warm (Stem.init _ _ _).pulses g,(Stem.shape a (magnify u)).endAt,Switch.shifted]

end Field.Pair.Prime.SixPulse.Command.Flag
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
