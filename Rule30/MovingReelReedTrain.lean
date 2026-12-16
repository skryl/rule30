import Rule30.MovingReelReedMark

/-!
Any finite list of independent data and veto pairs can be installed
between two fixed exteriors. Every bit gets one marked output at a
fixed site. Only a high datum with a low veto makes the output high.
-/
namespace Rule30.MovingReel.Reed
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit)
open Cancel.Feedback (wall target)
open Sieve (arrive Ready Tip)
open Gauge (base)

def train : List Slot → Row
  | [] => base
  | p::w => send p (train w)

def board (w : List Slot) := arrive (train w)
def hit (z : Row) := mark z ∧ z 6=true
def edge (n : Nat) : Int := -17-2112*↑n

variable {z : Row} {i : Nat} {p : Slot} {w : List Slot}

theorem loaded (w : List Slot) : Tip (train w) := by
  induction w with
  | nil => exact Sieve.bare
  | cons _ _ ih => exact tip ih _

theorem ready (w : List Slot) : Ready (board w) (train w) := by
  have g := (Sieve.enter (loaded w)).1
  rw [(Sieve.start _).1] at g
  exact g

theorem returns (f : Ready z (train w)) : Ready (run z (66*w.length)) base := by
  induction w generalizing z with
  | nil => exact f
  | cons p w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    exact ih (sent (p:=p) (y:=train w) f)

theorem visit (f : Ready z (train w)) (h : w[i]?=some p) :
    run z (66*i+32) 5=p.1 ∧ run z (66*i+36) 5=p.2 ∧ run z (66*i+41) 6=result p := by
  induction w generalizing z i with
  | nil => simp at h
  | cons b w ih =>
    rw [train] at f
    cases i with
    | zero =>
      have e : b=p := Option.some.inj h
      subst b;exact gate f
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (66*i)]
      simp only [Nat.add_assoc,run_add]
      simpa only [run_add] using ih (sent f) (i:=i) h

theorem allTimes (f : Ready z (train w)) (t : Nat) :
    hit (run z t) ↔ ∃i,(w.map result)[i]?=some true ∧ t=66*i+41 := by
  induction w generalizing t z with
  | nil =>
    exact iff_of_false (fun h=>still f t h.1) (by simp)
  | cons b w ih =>
    rw [train] at f
    by_cases h : t<66
    · rw [hit,timing f (loaded w) h]
      constructor
      · rintro ⟨rfl,e⟩
        rw [(gate f).2.2] at e
        exact ⟨0,congrArg some e,rfl⟩
      rintro ⟨i,q,l⟩
      have d : i=0 := by omega
      subst i
      have e : t=41 := by omega
      rw [e,(gate f).2.2]
      exact ⟨rfl,Option.some.inj q⟩
    rw [show t=66+(t-66) by omega,run_add,ih (sent f)]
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
    have f : Base (run (board w) (66*w.length)) (-17) (246-17) := by
      intro i h
      rw [g.1 _ (by omega),base,periodic]
      exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
    rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past f j (by unfold edge at l;omega)]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  rw [board,arrive,if_neg (by omega),target,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),wall]

end Rule30.MovingReel.Reed
