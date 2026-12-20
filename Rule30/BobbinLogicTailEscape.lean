import Rule30.BobbinLogicTailEcho
import Rule30.BobbinLogicReturnCallsAgesDirectPrismRing

/-! A lock with escapes. Between two runs of fours consider a
possible phase-one escape. Its three normalized words recur every
15 fours. A finite failed continuation therefore excludes escapes
after arbitrarily long delays. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock.Escape
open Drift (Sends)
open Action (rep)
open Ages (unitWord)
open Ages.Fold.Prism.Ring (four)
open Pulse (profile emit)
open Pulse.Lock (drift row stable follows)
set_option Elab.async false
set_option maxRecDepth 50000

def next (x : State) (p : Digit) := Exact.sendFast 0 (emit x p)

/-- A necessary test for the next n sweeps. Accept when division
might already have finished, even if other work is incomplete. -/
def room : Nat → State → State → State → Bool
  | 0,x,y,_ => x.ones.length==5 || (x.write==0 && y.write==0)
  | n+1,x,y,t => x.ones.length==5 || (x.write==0 && y.write==0 &&
    [0,1,2,3,4].any (fun q =>
      let p := q-t.write
      room n (next x q) (next y p) (next t p)))

variable {x y t s h : Tape}

theorem nextRow (x : Tape) (p : Digit) : next (profile x) p=profile (row p x) := by
  rw [next,Exact.sendFast.eq,row,Pulse.emitted x p]
  rfl

theorem must (d : Sends s x s unitWord) (g : Sends h y h (rep [2] 5))
    (e : Action.act t h=s++[3]) (n : Nat) : room n (profile x) (profile y) (profile t)=true := by
  induction n generalizing x y t h s with
  | zero =>
    cases s with
    | nil =>
      have v : x=unitWord := d.2
      rw [room,v]
      rfl
    | cons q s =>
      cases h with
      | nil => contradiction
      | cons p h =>
        rw [room,(stable d).1,(stable g).1]
        simp
  | succ n ih =>
    cases s with
    | nil =>
      have v : x=unitWord := d.2
      rw [room,v]
      rfl
    | cons q s =>
      cases h with
      | nil => contradiction
      | cons p h =>
        rw [Action.act,List.cons_append] at e
        obtain ⟨a,b⟩ := List.cons.inj e
        have eq : q-(profile t).write=p := by
          rw [←a,Action.translate,profile,show ∀i j : Digit,i+j-j=i by decide]
        rw [room,(stable d).1,(stable g).1,Bool.or_eq_true]
        right
        rw [beq_self_eq_true,Bool.true_and,Bool.true_and,List.any_eq_true]
        refine ⟨q,(show ∀r : Digit,r∈[0,1,2,3,4] by decide) _,?_⟩
        dsimp only
        rw [eq,nextRow,nextRow,nextRow]
        exact ih (stable d).2 (stable g).2 b

def guard (x y t : Tape) :=
  ∀q : Digit,drift q (Pulse.Lock.count x)=0 → drift q (Pulse.Lock.count y)=0 →
    q=4 ∨ (q=1 ∧ room 4 (profile (row 1 x)) (profile (row 1 y)) (profile (row 1 t))=false)

def cycle (x y t : Tape) := ∀n : Fin 15, guard (four n.val x) (four n.val y) (four n.val t)
instance (x y t : Tape) : Decidable (guard x y t) := by unfold guard;infer_instance
instance (x y t : Tape) : Decidable (cycle x y t) := by unfold cycle;infer_instance

open Ages.Fold.Prism.Ring (clean periodic repeats) in
theorem reset (a : (3:Digit)∉x) (b : (3:Digit)∉y) (c : (3:Digit)∉t) :
    guard (four 15 x) (four 15 y) (four 15 t) ↔ guard x y t := by
  simp only [guard,(clean a 15).2,(clean b 15).2,periodic,repeats a,repeats b,repeats c]

theorem survives (a : (3:Digit)∉x) (b : (3:Digit)∉y) (c : (3:Digit)∉t) (z : cycle x y t) :
    cycle (row 4 x) (row 4 y) (row 4 t) := by
  intro n
  rw [←four,←four,←four]
  by_cases e : n.val.succ=15
  · rw [e,reset a b c]
    exact z 0
  exact z ⟨n.val+1,by omega⟩

def sink (x y t : Tape) :=
  (3:Digit)∉x ∧ (3:Digit)∉y ∧ (3:Digit)∉t ∧ 6<x.length ∧ cycle x y t
instance (x y t : Tape) : Decidable (sink x y t) := by unfold sink;infer_instance

theorem fails (k : sink x y t) (d : Sends s x s unitWord) (g : Sends h y h (rep [2] 5))
    (e : Action.act t h=s++[3]) : False := by
  induction s generalizing x y t h with
  | nil =>
    have v : x=unitWord := d.2
    rw [v] at k
    exact (by decide : ¬6<unitWord.length) k.2.2.2.1
  | cons q s ih =>
    cases h with
    | nil => contradiction
    | cons p h =>
      obtain ⟨a,b,c,l,z⟩ := k
      rw [Action.act,List.cons_append,still _ c] at e
      obtain ⟨r,u⟩ := List.cons.inj e
      subst q
      have d' := (stable d).2
      have g' := (stable g).2
      have x0 : (profile (row p x)).write=0 := by
        cases s with
        | nil =>
          have v : row p x=unitWord := d'.2
          have w := longer x a p
          rw [v] at w
          exact False.elim ((by decide : ¬6<unitWord.length) (Nat.lt_of_lt_of_le l w))
        | cons => exact (stable d').1
      have y0 : (profile (row p y)).write=0 := by
        cases h with
        | nil => have f := congrArg List.length u;simp [Action.length] at f
        | cons => exact (stable g').1
      rw [Pulse.Lock.measure p x a] at x0
      rw [Pulse.Lock.measure p y b] at y0
      have f : guard x y t := z 0
      rcases f p x0 y0 with rfl|⟨rfl,j⟩
      · exact ih ⟨(follows _ a).1,(follows _ b).1,(follows _ c).1,Nat.lt_of_lt_of_le l
          (longer _ a _),survives a b c z⟩ d' g' u
      · rw [must (t:=row 1 t) d' g' u 4] at j
        contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock.Escape
