import Rule30.CompassBellCrestDeckConstruction
import Rule30.CompassPilotReach

/-!
For the plan's pilot each initial one has a position phase b. Its
three test values depend only on b, the input length, the total
number of ones and its index among ones, all modulo three. Emit
all values without testing for a first high or running passes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Trial
open Pulse (Word)
open Plan (pilot)
open Pilot (P add2 jump tags picture describe detects)
open Aligned (Before First frame)

def choose (d : Nat) (q r b : P) : Bool :=
  if d=0 then b==2 else if d=1 then q+b==2 else r+(q+b)==2

def wire (d : Nat) (q r : P) : List P → Word
  | [] => []
  | b::u => choose d q r b :: wire d (add2 q) (add2 r) u

def data (w : Word) (d : Nat) :=
  let z := describe 0 w
  if d<3 then wire d z.1 (jump z.1 z.2.length) z.2 else []

def flags (u : List P) := u.map (fun q => q==2)

theorem width (u : List P) (d : Nat) (q r : P) : (wire d q r u).length=u.length := by
  induction u generalizing q r with
  | nil => rfl
  | cons b u ih => rw [wire,List.length_cons,ih,List.length_cons]

theorem count (w : Word) (q : P) : (tags q w).length≤w.length := by
  induction w generalizing q with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    have := ih (Pilot.inc q)
    cases b <;> simp [tags] <;> omega

theorem fits (w : Word) (d : Nat) : (data w d).length≤Padded.span pilot w d := by
  have h := Padded.room pilot w d
  rw [data]
  split
  · rw [width]
    exact Nat.le_trans (count w 0) (by omega)
  exact Nat.zero_le _

theorem first (u : List P) (q r : P) : wire 0 q r u=flags u := by
  induction u generalizing q r with
  | nil => rfl
  | cons b u ih => rw [wire,ih];rfl

theorem second (u : List P) (q r : P) : wire 1 q r u=flags (Pilot.rotate q u) := by
  induction u generalizing q r with
  | nil => rfl
  | cons b u ih => rw [wire,ih,Pilot.rotate];rfl

theorem third (u : List P) (q r : P) : wire 2 q r u=flags (Pilot.rotate r (Pilot.rotate q u)) := by
  induction u generalizing q r with
  | nil => rfl
  | cons b u ih => rw [wire,ih,Pilot.rotate,Pilot.rotate];rfl

theorem admitted (z : Pilot.Summary) : true∈flags z.2 ↔ detects z := by
  simp [flags,detects]

theorem initial (w : Word) : picture (pilot.start w)=describe 0 w := by
  simp only [picture,Plan.Target.start,Plan.erase_pack]
  rfl

theorem active (w : Word) (d : Nat) (h : Before pilot (pilot.start w) d) :
    picture (frame pilot (pilot.start w) d)=iterateSource Pilot.go (describe 0 w) d := by
  rw [←initial]
  generalize pilot.start w=s at *
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [iterateSource,←Pilot.map s (h 0 (by omega))]
    exact ih _ (fun i l => h (i+1) (by omega))

theorem early (w : Word) (d : Nat) (h : First pilot (pilot.start w) d) : d<3 := by
  have g := Pilot.before _ d h.2
  obtain ⟨i,l,r⟩ := Pilot.early _ g
  by_cases e : i<d
  · exact False.elim (h.1 i e r)
  omega

theorem current (w : Word) (d : Nat) (h : Before pilot (pilot.start w) d) :
    true∈data w d ↔ pilot.reports (frame pilot (pilot.start w) d) := by
  by_cases g : d<3
  · rw [Pilot.report,active w d h,←admitted,data,if_pos g]
    rcases show d=0 ∨ d=1 ∨ d=2 by omega with rfl|rfl|rfl
    · rw [first];rfl
    · rw [second];rfl
    rw [third];rfl
  rw [data,if_neg g]
  exact iff_of_false (by simp) (fun m => g (early w d ⟨h,m⟩))

def deck : Deck pilot := ⟨3,data,fits,current,early⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Trial
