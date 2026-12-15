import Rule30.ForwardWeaveFlow

/-!
At every site touched by a live trit, test for an end trit on a physical
zero. The tests cover intermediate cells as well as stationary relays
in the moving frame. No activation, tap identity, controller phase or
time signal enters the test. END itself is still auxiliary.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

open ForwardWave (first)
open Queue (code)

variable {p : Program} {w : Word} {q : Config p} {r v : Port p w}
  {i n s l : Nat} {x : Digit}

theorem stop (g : r.Represents q) (b : r.post.hit n=true) (f : r.input n=none) :
    halted q := by
  rw [g.polarity,decide_eq_true_eq] at b
  rw [show n=2*(n/2) by omega,(g.odd _).2] at f
  exact List.head?_eq_none_iff.mp f

theorem sound (g : r.Represents q) (a : first p≤l) (f : Flow l r s i x)
    (b : x=none) (z : cell p w s i=false) : Halts CTS.next halted q := by
  induction f generalizing q with
  | @wire l r n i u h =>
    have e := (dark (r.post.reached n) (by omega) h z).2
    exact ⟨0,stop g e b⟩
  | pass h _ ih =>
    obtain ⟨m,t⟩ := ih (g.step h) (ForwardWave.reaches p _) b z
    exact ⟨m+1,t⟩

theorem complete (g : r.Represents q) (a : l<station p r.post.rank)
    (h : Halts CTS.next halted q) :
    ∃ s i, Flow l r s i none ∧ cell p w s i=false := by
  obtain ⟨n,u⟩ := h
  induction n generalizing q r l with
  | zero =>
    change q.tape=[] at u
    have z : r.input 0=none := by rw [g.opening,u];rfl
    refine ⟨r.post.time 0,station p r.post.rank,?_,?_⟩
    · rw [←z]
      exact .wire a (Nat.le_refl _)
    rw [written (reached (r.post.reached 0) (ForwardWave.reaches p _) (Nat.le_refl _))]
    rw [r.post.first.2];rfl
  | succ n ih =>
    obtain ⟨v,y⟩ := g.sends
    obtain ⟨s,i,f,d⟩ := ih (g.step y) (ForwardWave.deeper p y.data.deeper) u
    exact ⟨s,i,.pass y f,d⟩

/-- A label carried by a live message. On the odd site of a pair, retain
it locally for the one tick needed to see the complement. -/
def Carries (l : Nat) (r : Port p w) (t : Nat) (a : Int) (x : Digit) :=
  ∃ s i, Flow l r s i x ∧ date p s i=t ∧ site p s i=a

def report (l : Nat) (r : Port p w) :=
  ∃ t a, Carries l r t a none ∧ run ((code p).row w) t a=false

theorem coordinate {t : Nat} {a : Int} {y : Digit} (g : r.Represents q)
    (e : Carries l r t a x) (d : Carries l r t a y) : x=y := by
  obtain ⟨s,i,h,rfl,rfl⟩ := e
  obtain ⟨b,k,z,u,v⟩ := d
  unfold site at v
  have m : k=i := by omega
  subst k
  have e : 0<ForwardWave.period p := Nat.lt_of_le_of_lt (Nat.zero_le _) (ForwardWave.short p)
  rw [date,date] at u
  obtain rfl := Nat.eq_of_mul_eq_mul_left e (Nat.add_right_cancel u)
  exact h.unique g z

theorem alarm (g : r.Represents q) (u : first p≤l) (a : l<station p r.post.rank) :
    Halts CTS.next halted q ↔ report l r := by
  constructor
  · intro h
    obtain ⟨s,i,z,m⟩ := complete g a h
    exact ⟨_,_,⟨s,i,z,rfl,rfl⟩,m⟩
  rintro ⟨_,_,⟨s,i,z,rfl,rfl⟩,m⟩
  exact sound g u z rfl m

end Rule30.ForwardWeave
