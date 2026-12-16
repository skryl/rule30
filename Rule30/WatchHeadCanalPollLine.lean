import Rule30.WatchHeadCanalPollClock

/-! An arbitrarily long line of addresses on one periodic medium.
An untouched period passes control east. The first occupied period
either blocks the entire suffix or starts exactly one first alarm.
The row construction also permits an infinite sequence of masks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
open Repetition (vote)
open Meter.Thirteen (Active Released)

abbrev Mask := Bool × Bool × Bool
def blank : Mask := (false,false,false)
def marked (m : Mask) := m.1 || m.2.1 || m.2.2
def high (m : Mask) := vote m.1 m.2.1 m.2.2
def slot (i : Int) := (i-1).toNat/533
def line (w : Nat → Mask) : Row := fun i =>
  let n := slot i
  row (post n) (w n).1 (w n).2.1 (w n).2.2 i

def Pending (w : Nat → Mask) (n : Nat) := ∀ j<n,w j=blank
def Nearest (w : Nat → Mask) (n : Nat) := Pending w n ∧ w n≠blank
def Answer (w : Nat → Mask) := ∃ n,Nearest w n ∧ high (w n)=true

variable {w : Nat → Mask} {n : Nat}

theorem mark (m : Mask) : marked m=true ↔ m≠blank := by
  obtain ⟨a,b,c⟩ := m
  cases a <;> cases b <;> cases c <;> decide

theorem prior (n : Nat) (a b c : Bool) (i : Int) (h : i≤post n) :
    row (post n) a b c i=sea 0 11 i := by
  rw [row,change,align,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Bool.xor_false]

theorem Pending.prefix (h : Pending w n) :
    Input (line w) (post n) (w n).1 (w n).2.1 (w n).2.2 := by
  intro i l
  unfold post at l
  by_cases k : slot i=n
  · simp only [line,k]
  have e : slot i<n ∧ i≤post n := by unfold post slot at *;omega
  simp only [line,h _ e.1,blank,untouched,align]
  exact (prior n _ _ _ i e.2).symm

theorem Nearest.accept (h : Nearest w n) (q : high (w n)=true) :
    Released (line w) (laps n) :=
  h.1.prefix.release q

theorem Nearest.silence (h : Nearest w n) (q : high (w n)=false) :
    Active (line w) :=
  h.1.prefix.refuse q ((mark _).mpr h.2)

theorem emptyLine (h : ∀ i,w i=blank) : line w=sea 0 11 := by
  funext i
  simp only [line,h,blank,untouched,align]

theorem nearest (h : w n ≠ blank) : ∃j,Nearest w j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃j,j<n ∧ w j≠blank
    · obtain ⟨j,l,m⟩ := e
      exact ih j l m
    exact ⟨n,fun j l => Classical.byContradiction fun m => e ⟨j,l,m⟩,h⟩

theorem standby (h : ¬Answer w) : Active (line w) := by
  by_cases e : ∃i,w i≠blank
  · obtain ⟨i,m⟩ := e
    obtain ⟨j,r⟩ := nearest m
    exact r.silence (Bool.eq_false_iff.mpr fun k => h ⟨j,r,k⟩)
  have v : ∀ i, w i=blank := fun i => Classical.byContradiction fun m => e ⟨i,m⟩
  rw [emptyLine v,←untouched]
  exact running 0 (by decide)

theorem result (w : Nat → Mask) :
    ((∃ t,Meter.alarm (run (line w)) t) ↔ Answer w) ∧
    ((∃ t,Meter.Thirteen.alarm (run (line w)) t) ↔ Answer w) ∧
    ((∃ j,Meter.Thirteen.empty (line w) j) ↔ Answer w) := by
  have u : Pending w 0 := fun j l => by omega
  obtain ⟨a,b,c,d⟩ := u.prefix.accept.verdict
  rw [d,c,b]
  have y : (∃j,Meter.Thirteen.requested (line w) j) ↔ Answer w := by
    constructor
    · rintro ⟨j,s⟩
      exact Classical.byContradiction fun h => (standby h).low _ s
    rintro ⟨n,m,v⟩
    exact ⟨_,(m.accept v).first.1⟩
  exact ⟨y,y,y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
