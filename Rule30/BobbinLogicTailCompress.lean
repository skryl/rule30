import Rule30.BobbinLogicTailEscape

/-! Collapse unbounded runs of phase four to the fifteen possible
first phase-one exits. The terminal output is preserved literally. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock.Compress
open Drift (Sends)
open Action (rep)
open Ages (unitWord)
open Ages.Fold (Same)
open Ages.Fold.Prism.Ring (four repeats)
open Pulse (profile)
open Pulse.Lock (row stable follows drift)
set_option Elab.async false

def Closes (x y t r : Tape) :=
  ∃s h, Sends s x s unitWord ∧ Sends h y h (rep [2] 5) ∧ Sends h t (s++[3]) r

def after (k : Nat) (x : Tape) := row 1 (four k x)

/-- For each of the counts of 0, 2 and 4, at least one of the
two populations has a nonzero residue. -/
def separate (x y : Tape) :=
  let a := Pulse.Lock.count x
  let b := Pulse.Lock.count y
  (a.z=0 → b.z≠0) ∧ (a.t=0 → b.t≠0) ∧ (a.f=0 → b.f≠0)

variable {x y t r x' y' t' : Tape}

theorem rotated (a : (3:Digit)∉x) (b : (3:Digit)∉y) (f : separate x y) :
    separate (row 4 x) (row 4 y) := by
  unfold separate
  rw [(follows _ a).2,(follows _ b).2]
  exact ⟨f.2.1,f.2.2,f.1⟩

theorem restrict (f : separate x y) (p : Digit) (u : drift p (Pulse.Lock.count x)=0)
    (v : drift p (Pulse.Lock.count y)=0) : p=1 ∨ p=4 := by
  have h := (show ∀d : Digit,d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by decide) p
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (f.2.2 u v)
  · exact .inl rfl
  · exact False.elim (f.2.1 u v)
  · exact False.elim (f.1 u v)
  exact .inr rfl

theorem wider (a : (3:Digit)∉x) (l : 6<x.length) (n : Nat) : 6<(after n x).length := by
  induction n generalizing x with
  | zero => exact Nat.lt_of_lt_of_le l (longer x a 1)
  | succ n ih => exact ih (follows _ a).1 (Nat.lt_of_lt_of_le l (longer x a 4))

theorem change (a : Same x' x) (b : Same y' y) (c : Same t' t)
    (l : 6<x.length) (k : Closes x y t r) : Closes x' y' t' r := by
  obtain ⟨s,h,d,g,e⟩ := k
  cases s with
  | nil =>
    have z : x=unitWord := d.2
    rw [z] at l
    exact False.elim ((by decide : ¬6<unitWord.length) l)
  | cons q s =>
    cases h with
    | nil => have u := e.1;contradiction
    | cons p h =>
      refine ⟨q::s,p::h,⟨Normal.same a _ |>.trans d.1,?_⟩,
        ⟨Normal.same b _ |>.trans g.1,?_⟩,⟨Normal.same c _ |>.trans e.1,?_⟩⟩
      · rw [Action.below,a.every];exact d.2
      · rw [Action.below,b.every];exact g.2
      · rw [Action.below,c.every];exact e.2

theorem compress (a : (3:Digit)∉x) (b : (3:Digit)∉y) (c : (3:Digit)∉t)
    (l : 6<x.length) (f : separate x y) (k : Closes x y t r) :
    ∃i : Fin 15, Closes (after i.val x) (after i.val y) (after i.val t) r := by
  obtain ⟨s,h,d,g,e⟩ := k
  induction s generalizing x y t h with
  | nil =>
    have z : x=unitWord := d.2
    rw [z] at l
    exact False.elim ((by decide : ¬6<unitWord.length) l)
  | cons q s ih =>
    cases h with
    | nil => have v := e.1;contradiction
    | cons p h =>
      obtain ⟨u,v⟩ := e
      rw [Action.act,List.cons_append,still _ c] at u
      obtain ⟨eq,j⟩ := List.cons.inj u
      subst q
      have d' := (stable d).2
      have g' := (stable g).2
      have x0 : (profile (row p x)).write=0 := by
        cases s with
        | nil =>
          have z : row p x=unitWord := d'.2
          have w := longer x a p
          rw [z] at w
          exact False.elim ((by decide : ¬6<unitWord.length) (Nat.lt_of_lt_of_le l w))
        | cons => exact (stable d').1
      have y0 : (profile (row p y)).write=0 := by
        cases h with
        | nil => have w := congrArg List.length j;simp [Action.length] at w
        | cons => exact (stable g').1
      rw [Pulse.Lock.measure p x a] at x0
      rw [Pulse.Lock.measure p y b] at y0
      rcases restrict f p x0 y0 with rfl|rfl
      · exact ⟨0,s,h,d',g',j,v⟩
      obtain ⟨i,k⟩ := ih (follows _ a).1 (follows _ b).1 (follows _ c).1
        (Nat.lt_of_lt_of_le l (longer _ a 4)) (rotated a b f) h d' g' ⟨j,v⟩
      change Closes (after (i.val+1) x) (after (i.val+1) y) (after (i.val+1) t) r at k
      by_cases z : i.val+1=15
      · rw [z] at k
        exact ⟨0,change (repeats a).symm (repeats b).symm (repeats c).symm (wider a l 15) k⟩
      exact ⟨⟨i.val+1,by omega⟩,k⟩

theorem add (a : (3:Digit)∉x) (b : (3:Digit)∉y) (c : (3:Digit)∉t) (p : Digit)
    (k : Closes (row p x) (row p y) (row p t) r) : Closes x y t r := by
  obtain ⟨s,h,d,g,e⟩ := k
  refine ⟨p::s,p::h,⟨?_,d.2⟩,⟨?_,g.2⟩,⟨?_,e.2⟩⟩
  · rw [Action.act,still _ a];exact congrArg (List.cons p) d.1
  · rw [Action.act,still _ b];exact congrArg (List.cons p) g.1
  · rw [Action.act,still _ c];exact congrArg (List.cons p) e.1

theorem expand (a : (3:Digit)∉x) (b : (3:Digit)∉y) (c : (3:Digit)∉t)
    (i : Nat) (k : Closes (after i x) (after i y) (after i t) r) : Closes x y t r := by
  induction i generalizing x y t with
  | zero => exact add a b c 1 k
  | succ n ih => exact add a b c 4 (ih (follows _ a).1 (follows _ b).1 (follows _ c).1 k)

theorem exact (a : (3:Digit)∉x) (b : (3:Digit)∉y) (c : (3:Digit)∉t)
    (l : 6<x.length) (f : separate x y) :
    Closes x y t r ↔ ∃i : Fin 15, Closes (after i.val x) (after i.val y) (after i.val t) r :=
  ⟨compress a b c l f,fun ⟨i,k⟩ => expand a b c i.val k⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock.Compress
