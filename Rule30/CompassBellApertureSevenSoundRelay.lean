import Rule30.CompassBellApertureSevenSoundPulse

/-!
Move the generated Queue write by multiples of the complete medium.
This leaves the default western half literally unchanged. An optional
independent cutoff tests the arrival, without access to the sender.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def clip : Option Nat → Row → Row
  | none => id
  | some d => gate d

def Allows (p : Option Nat) (t : Nat) : Prop := ∀ d,p=some d → t<d

def sender (m : Nat) (b : Bool) := Canal.board (13*m) [b]
def wire (p : Option Nat) (m : Nat) (b : Bool) := clip p (sender m b)
def arrival (m : Nat) := 1142+1677*m
def deadline (n : Nat) := 1143+1677*n
def bid (n : Nat) := some (deadline n)
def site (m : Nat) : Int := Canal.site (13*m)+248

theorem lower (m : Nat) (b : Bool) : Lower (sender m b) 0 0 := by
  intro i
  rw [sender,Canal.board,show (0:Int)-↑i=Canal.site (13*m)-↑(533*m+i:Nat) by
    unfold Canal.site;omega,Canal.lower,←Canal.period 0 (533*m+i),
    show (533*m+i)%533=i%533 by omega,Canal.period]

theorem first (m : Nat) : First (sender m true) (arrival m) := by
  rw [sender,show arrival m=1142+129*(13*m) by unfold arrival;omega]
  exact Canal.first _

theorem before (m : Nat) (b : Bool) : Quiet (sender m b) (arrival m) := by
  cases b
  · exact fun i _ h => Canal.zero _ ⟨i,h⟩
  exact (first m).2

theorem accept (p : Option Nat) (m : Nat) (h : Allows p (arrival m)) :
    First (wire p m true) (arrival m) := by
  cases p with
  | none => exact first m
  | some d => exact (gated (lower m true) d).first (first m) (h _ rfl)

theorem reject (p : Option Nat) (m : Nat) (b : Bool) (h : ¬(b=true ∧ Allows p (arrival m))) :
    ¬alarm.eventually (wire p m b) := by
  cases b
  · cases p with
    | none => exact Canal.zero _
    | some d => exact (gated (lower m false) d).closed (fun i _ a => Canal.zero _ ⟨i,a⟩)
  cases p with
  | none => exact False.elim (h ⟨rfl,fun _ e => by contradiction⟩)
  | some d =>
    have a : d≤arrival m := by
      apply Classical.byContradiction;intro e
      exact h ⟨rfl,fun j r => by cases r;omega⟩
    exact (gated (lower m true) d).closed (fun i l => before m true i (by omega))

theorem resolved (p : Option Nat) (m : Nat) (b : Bool) :
    alarm.eventually (wire p m b) ↔ b=true ∧ Allows p (arrival m) := by
  constructor
  · intro g
    exact Classical.byContradiction (fun h => reject p m b h g)
  rintro ⟨rfl,h⟩
  exact ⟨_,(accept p m h).1⟩

theorem timed (n m : Nat) : Allows (bid n) (arrival m) ↔ m≤n := by
  simp only [Allows,bid,Option.some.injEq,arrival,deadline]
  constructor
  · intro h;have := h _ rfl;omega
  intro h d r;omega

theorem probe (p : Option Nat) (m : Nat) (b : Bool) (t : Nat)
    (l : t+4≤arrival m) (e : t%13=0) (u : Allows p t) :
    Probe (run (wire p m b) t) := by
  have a := blank (t:=t) (lower m b) (fun i r => before m b i (by omega)) e
  cases p with
  | none => exact a
  | some d =>
    have v := u d rfl
    have w := (gated (lower m b) d).walk (t:=t) (by omega)
      (fun i r => before m b i (by omega))
    rw [show d-t=d-(t+1)+1 by omega] at w
    rw [wire,clip,Probe,←w.now,←w.east _ (by decide),←w.east _ (by decide)]
    exact a

end Rule30.Watched.Control.Seven.Edge.Sound
