import Rule30.MovingReelReflexMark

/-!
Any finite list of independent data and dual veto triples can be installed
between two fixed exteriors. Every bit gets one marked output at a
fixed site. Both vetoes must be low for a high datum to survive.
-/
namespace Rule30.MovingReel.Reflex
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit)
open Cancel.Feedback (wall target)
open Sieve (arrive Ready)
open Gauge (base)

abbrev Slot := Reed.Slot × Bool
def early (r : Slot) := Reed.result r.1
def late (r : Slot) := early r && !r.2

def train : List Slot → Row
  | [] => base
  | p::w => Pulse.send (plan p.1 p.2) (train w)

def board (w : List Slot) := arrive (train w)
def hit (z : Row) := mark z ∧ z 6=true
def edge (n : Nat) : Int := -17-2464*↑n

variable {z : Row} {i : Nat} {p : Slot} {w : List Slot}

theorem fit (w : List Slot) : Tip (train w) := by
  induction w with
  | nil =>
    intro j _ _
    rw [train,base,periodic,wall]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  | cons _ _ ih => exact tip ih _ _

theorem ready (w : List Slot) : Ready (board w) (train w) := by
  have g := (Sieve.enter (y:=train w) (fun j l=>fit w j (by omega))).1
  rw [(Sieve.start _).1] at g
  exact g

theorem returns (f : Ready z (train w)) : Ready (run z (77*w.length)) base := by
  induction w generalizing z with
  | nil => exact f
  | cons p w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    exact ih (Pulse.sent (p:=plan p.1 p.2) (y:=train w) f)

theorem position (f : Ready z (train w)) (h : w[i]?=some p) :
    ∃y,loaded p.1 p.2 (run z (77*i)) y := by
  induction w generalizing z i with
  | nil => simp at h
  | cons b w ih =>
    rw [train] at f
    cases i with
    | zero =>
      have e : b=p := Option.some.inj h
      subst b;exact ⟨train w,f⟩
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm,run_add]
      exact ih (Pulse.sent (p:=plan b.1 b.2) (y:=train w) f) (i:=i) h

theorem visit (f : Ready z (train w)) (h : w[i]?=some p) :
    run z (77*i+32) 5=p.1.1 ∧ run z (77*i+36) 5=p.1.2 ∧
    run z (77*i+41) 6=early p ∧ run z (77*i+42) 5=p.2 ∧
    run z (77*i+44) 6=(run z (77*i+41) 6 && !run z (77*i+42) 5) := by
  obtain ⟨y,a⟩ := position f h
  simp only [run_add]
  rw [a.pins.2.2.1]
  exact ⟨a.pins.1,a.pins.2.1,a.entry.1,rfl,a.cascade.2.2.2⟩

theorem allTimes (f : Ready z (train w)) (t : Nat) :
    hit (run z t) ↔ ∃i,(w.map late)[i]?=some true ∧ t=77*i+44 := by
  induction w generalizing t z with
  | nil =>
    exact iff_of_false (fun h=>still f t h.1) (by simp)
  | cons b w ih =>
    change loaded b.1 b.2 z (train w) at f
    by_cases h : t<77
    · rw [hit,timing (p:=b.1) (u:=b.2) (y:=train w) f (fit w) h]
      constructor
      · rintro ⟨rfl,e⟩
        rw [f.cascade.2.2.2,f.entry.1] at e
        exact ⟨0,congrArg some e,rfl⟩
      rintro ⟨i,q,l⟩
      have d : i=0 := by omega
      subst i
      have e : t=44 := by omega
      rw [e,f.cascade.2.2.2,f.entry.1]
      exact ⟨rfl,Option.some.inj q⟩
    rw [show t=77+(t-77) by omega,run_add,ih f.sent]
    constructor
    · rintro ⟨i,q,l⟩
      exact ⟨i+1,q,by omega⟩
    rintro ⟨i,q,l⟩
    cases i with
    | zero => omega
    | succ i => exact ⟨i,q,by omega⟩

theorem finite (w : List Slot) (j : Int) (l : j<edge w.length ∨ 16<j) :
    board w j=bit (246+j) := by
  rcases l with l|l
  · have g := returns (ready w)
    have f : Base (run (board w) (77*w.length)) (-17) (246-17) := by
      intro i h
      rw [g.1 _ (by omega),base,periodic]
      exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
    rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past f j (by unfold edge at l;omega)]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  rw [board,arrive,if_neg (by omega),target,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),wall]

end Rule30.MovingReel.Reflex
