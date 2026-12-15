import Rule30.DoubleTapePentRewriteReportCode

/-!
A transparent marker with an arbitrary downstream tape. Its opening is
the standard trit delimiter. The final key restores all three incoming
phases before the active payload starts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch
open Routing.Op
set_option Elab.async false

def wait (m : Nat) := 404*(3*m+2)
def lead (i : Nat) : Nat → Row → Row
  | 0,y => y
  | n+1,y => Three.make (Three.Safe.word i) (lead (i+1) n y)

def cover (m : Nat) (y : Row) := lead 0 (3*m+1) (Three.make 1 y)

variable {x y : Row} {i j n m : Nat} {q : Three.State}

theorem lead.pins (i n : Nat) (h : Pins x j y) :
    Pins (lead i n x) (404*n+j) (lead i n y) := by
  induction n generalizing i with
  | zero => simpa [lead] using h
  | succ n ih =>
    rw [lead,lead,Nat.mul_succ,Nat.add_comm (404*n),Nat.add_assoc]
    exact Three.make.pins _ (ih _)

theorem cover.pins (m : Nat) (h : Pins x j y) :
    Pins (cover m x) (wait m+j) (cover m y) := by
  rw [cover,cover,wait,Nat.mul_succ,Nat.add_assoc]
  exact lead.pins _ _ (Three.make.pins _ h)

theorem lead.blank (i n : Nat) :
    lead i n (fun _ => false)=Three.build Three.Safe.word i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [lead,Three.build,ih]

theorem mark (l : Down x (cover m y)) (a : Three.Mode x q) : Three.Safe.Here (3*m) x q := by
  refine ⟨?_,a⟩
  have e : Pins (Three.make 1 y) 0 (fun _ => false) := fun _ lo hi => by omega
  have v := lead.pins 0 (3*m+1) e
  rw [lead.blank,Nat.add_zero] at v
  intro i lo hi
  exact (l i hi).trans ((v i lo hi).trans
    (Three.tape.prefix Three.Safe.word 0 (3*m+1) i lo hi).symm)

theorem lead.run (l : Down x (lead i n y))
    (a : Three.Mode x (Three.state Three.Safe.word q i)) :
    Down (Rule30.run x (404*n)) y ∧
      Three.Mode (Rule30.run x (404*n)) (Three.state Three.Safe.word q (i+n)) := by
  induction n generalizing x i with
  | zero => exact ⟨l,a⟩
  | succ n ih =>
    rw [lead] at l
    obtain ⟨d,b⟩ := l.send a
    rw [Nat.mul_succ,Nat.add_comm,run_add,show i+(n+1)=i+1+n by omega]
    exact ih (i:=i+1) d b

private theorem three (q : Three.State) : Three.next 0 (Three.next 0 (Three.next 0 q))=q := by
  decide +revert +kernel

private theorem two (q : Three.State) : Three.next 1 (Three.next 1 q)=q := by
  decide +revert +kernel

theorem identity (m : Nat) (q : Three.State) :
    Three.next 1 (Three.state Three.Safe.word q (3*m+1))=q := by
  induction m with
  | zero => exact two q
  | succ m ih =>
    rw [show 3*(m+1)+1=3*m+1+1+1+1 by omega,Three.state,Three.state,Three.state]
    simp only [Three.Safe.word,Nat.succ_ne_zero,if_false]
    rw [three]
    exact ih

theorem leave (l : Down x (cover m y)) (a : Three.Mode x q) :
    Down (run x (wait m)) y ∧ Three.Mode (run x (wait m)) q := by
  have e := lead.run (q:=q) (i:=0) (n:=3*m+1) (y:=Three.make 1 y) l a
  rw [Nat.zero_add] at e
  have v := e.1.send e.2
  rw [wait,Nat.mul_succ,run_add]
  rwa [identity] at v

def high (q : Three.State) := decide (q≠0)
theorem sends (a : Three.Mode x q) : Signal x (high q) := by
  have c : ∀ z : Three.State, 1<Three.width z ∧
      (Three.raw z).testBit 0=high z ∧ (Three.raw z).testBit 1=true := by decide +kernel
  have u := (c q).1
  exact ⟨(a.now 0 (by omega)).trans (c q).2.1,(a.now 1 u).trans (c q).2.2⟩

def trit (s : State) : Three.State := if s=0 then 0 else if s=1 then 1 else 2

theorem high_trit (s : State) : high (trit s)=active s := by decide +revert +kernel

theorem small {s : State} (a : Mode x s) (b : s.val≤2) : Three.Mode x (trit s) := by
  rcases cases5 s with rfl|rfl|rfl|rfl|rfl
  · exact a.zero
  · exact a.one
  · exact ⟨a.now,a.later 2 (by decide) (by decide)⟩
  · contradiction
  contradiction

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch
