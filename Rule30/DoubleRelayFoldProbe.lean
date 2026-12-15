import Rule30.DoubleRelayFoldBranch

/-!
Bounded local control. Three possible high digits and the current
live bit suffice at any instruction boundary. The clock supplies
the phase and tells whether a requested digit is still present.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape flow low)

def classOf (d : OutPort.Digit) := decide (2≤d.val)
def select (a b c : Option Bool) : Part :=
  if b=none then .finish
  else if b=some true then
    .credit (if c=some false then 0 else 1) 0
  else if c=some false then .debit 0 1 false
  else .debit 0 0 (decide (a=some true))

def probe (ds : Tape) :=
  select (ds[3]?.map classOf) (ds[4]?.map classOf) (ds[9]?.map classOf)

def observe (ds : Tape) (q : Bool) (i : Nat) :=
  let j := probe (List.replicate i 0++ds)
  dispatch (j.during (restore j i q) i)

namespace Part

theorem small (k : Part) : probe k.tape=k.tiny := by
  cases k with
  | finish => rfl
  | credit r h =>
    cases r with
    | succ r => rfl
    | zero =>
      rw [tape,front]
      cases (1+h)/2 <;> rfl
  | debit a n b =>
    cases n with
    | succ n => cases n <;> rfl
    | zero =>
      cases a with
      | zero => rw [tape,Nat.add_zero,zero];cases b <;> rfl
      | succ a => rw [tape,Nat.add_zero,positive _ (by omega)];cases b <;> rfl

variable {k : Part} {i : Nat} (q : Bool)

theorem frontProbe (e : i<k.steps) (l : i<4) :
    observe (k.suffix i) (k.gate q i) i=dispatch (k.during q i) := by
  have g : k.gate q i=q := by rw [gate,early e l,Wire.neutral]
  rw [observe,g,suffix,←early e l,←List.append_assoc,List.take_append_drop,←k.split,k.small]
  have r (j : Part) : restore j i q=q := by cases j <;> simp [restore,show i≠4 by omega]
  simp only [r]
  exact equivalent e q

theorem tailProbe (e : 4<k.steps) :
    observe (k.suffix 4) (k.gate q 4) 4=dispatch (k.during q 4) := by
  cases k with
  | finish => rw [steps] at e;omega
  | credit r h =>
    have p : probe (List.replicate 4 0++(credit r h).suffix 4)=probe (credit r h).tape := by
      rw [(credit r h).split]
      rfl
    rw [observe,p,small]
    have u : restore (credit r h).tiny 4 ((credit r h).gate q 4)=q := by
      cases r <;> cases q <;> rfl
    simp only [u];exact equivalent e q
  | debit a n b =>
    cases n with
    | succ n =>
      have p : List.replicate 4 0++(debit a (n+1) b).suffix 4=(debit a (n+1) b).tape := by
        rw [(debit a (n+1) b).split];rfl
      rw [observe,p,small]
      have u : restore (debit a (n+1) b).tiny 4 ((debit a (n+1) b).gate q 4)=q := by
        cases q <;> rfl
      simp only [u];exact equivalent e q
    | zero =>
      have p : List.replicate 4 0++(debit a 0 b).suffix 4=(debit a 0 false).tape := by
        rw [(debit a 0 false).split];rfl
      rw [observe,p,small]
      cases b <;> cases q <;> rfl

theorem localExit (e : i<k.steps) :
    observe (k.suffix i) (k.gate q i) i=dispatch (k.during q i) := by
  by_cases h : i<4
  · exact frontProbe q e h
  have t : k.steps≤5 := by cases k <;> simp [steps]
  have v : i=4 := by omega
  subst i;exact tailProbe q e

end Part
end Rule30.Two.Feedback.Five.Watch.Fold
