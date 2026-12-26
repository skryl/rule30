import Rule30.BobbinLogicTailTrioCountdown

/-! A supply of identical selectors works for every control state
and every supported digit. The remaining pair at an earlier date
depends only on the date. It does not depend on which rows executed.
This construction stores a finite supply in the input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

def period (h k : Nat) := h+1+(space k+1)

variable {h k : Nat}
def selector (p : Table h k) := cabinet h (operation p)

def phases (q : Word) (k : Nat) (b : Bool) := bits q ++ runBits k b

theorem slots (q : Word) (l : q.length=h) (k : Nat) (b : Bool) :
    (phases q k b).length = period h k := by
  simp only [phases,period,bits,runBits,empties,List.length_append,List.length_cons,
    List.length_replicate,l]

inductive Runs (p : Table h k) : Nat → Word → Nat → Word → Nat → Word → Prop
  | done {q x} (l : q.length=h) : Runs p 0 q x q x []
  | more {q b x n r y w} (l : q.length=h)
      (a : Runs p n (p q b).next (Factor.eval (p q b).op x) r y w) :
      Runs p (n+1) q (5*x+digit (index b)) r y (phases q k b ++ w)

variable {p : Table h k} {n m : Nat} {q r w : Word} {x y : Nat}

theorem Runs.length (t : Runs p n q x r y w) : w.length = period h k * n := by
  induction t with
  | done => rw [Nat.mul_zero];rfl
  | more l a ih =>
    rw [List.length_append,slots _ l,ih,Nat.mul_succ,Nat.add_comm]

theorem advance {f g : Pair} (c : Standby (period h k) f g) (p : Table h k)
    (q : Word) (l : q.length=h) (b : Bool) (x : Nat) {u v : Tape}
    (d : Sends (trace (phases q k b)) u (trace (phases q k b)) v) :
    turns (state q ((stack (selector p) f).load u) (5*x+digit (index b)))
      (100*period h k) =
      state (p q b).next (g.load v) (Factor.eval (p q b).op x) := by
  have a := c.applies _ (slots q l k b) d
  obtain ⟨s,i,j⟩ := between (a:=bits q) (b:=runBits k b) a
  rw [stackLoad,period,Nat.mul_add,turns.add,selector,selectRow _ _ _ l _ i]
  exact regenerate p q b x j

/-- A chain records how the supply changes between two dates.
It is independent of both the arithmetic run and the interior word. -/
inductive Chain (p : Table h k) : Nat → Pair → Pair → Prop
  | done {f} : Chain p 0 f f
  | step {f g e n} (a : Standby (period h k) f g) (z : Chain p n g e) :
      Chain p (n+1) (stack (selector p) f) e

variable {f g d e : Pair}

theorem Chain.after (a : Chain p n f g) (b : Chain p m g d) :
    Chain p (n+m) f d := by
  induction a with
  | done => rw [Nat.zero_add];exact b
  | step c z ih => rw [Nat.succ_add];exact .step c (ih b)

theorem Chain.cut (a : Chain p (n+m) f g) :
    ∃s, Chain p n f s ∧ Chain p m s g := by
  induction n generalizing f with
  | zero => rw [Nat.zero_add] at a;exact ⟨f,.done,a⟩
  | succ n ih =>
    rw [Nat.succ_add] at a
    cases a with
    | step c z =>
      obtain ⟨s,i,j⟩ := ih z
      exact ⟨s,.step c i,j⟩

theorem Chain.carry (a : Chain p n f g) (b : Standby (period h k*n) d e) :
    Chain p n (stack f d) (stack g e) := by
  induction a generalizing d with
  | done =>
    rw [Nat.mul_zero] at b
    rcases b with ⟨i,j⟩
    cases d;cases e;cases i;cases j
    exact .done
  | step c z ih =>
    rw [Nat.mul_succ,Nat.add_comm] at b
    obtain ⟨u,i,j⟩ := b.cut
    rw [stackAssoc]
    exact .step (c.join i) (ih j)

theorem Chain.execute (a : Chain p n f g) (t : Runs p n q x r y w)
    {u v : Tape} (c : Sends (trace w) u (trace w) v) :
    turns (state q (f.load u) x) (100*period h k*n)=state r (g.load v) y := by
  induction a generalizing q x w u with
  | done =>
    cases t
    rw [Nat.mul_zero,turns,show u=v from c.2]
  | step b z ih =>
    cases t with
    | @more q i x n r y w l m =>
      obtain ⟨s,c₁,c₂⟩ := between (a:=phases q k i) (b:=w) c
      rw [Nat.mul_succ,Nat.add_comm _ (100*period h k),turns.add,advance b p q l i x c₁]
      exact ih m c₂

theorem vacant (n : Nat) : Wait n [] [] := by
  induction n with
  | zero => exact .now
  | succ n ih => exact .step (fun _ => Sends.empty _) ih

theorem first (p : Table h k) : Chain p 1 (selector p) empty := by
  have a : Standby (period h k) empty empty := ⟨vacant _,vacant _⟩
  have j : Chain p 1 (stack (selector p) empty) empty := .step a .done
  rwa [show stack (selector p) empty = selector p by
    simp only [stack,empty,List.append_nil,List.nil_append]] at j

def supply (p : Table h k) : Nat → Pair
  | 0 => empty
  | 1 => selector p
  | m+2 =>
    let n := (m+2)/2
    merge (period h k*n) (supply p n) (supply p (m+2-n))
termination_by n => n
decreasing_by all_goals omega

theorem sufficient (p : Table h k) (n : Nat) : Chain p n (supply p n) empty := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [supply];exact .done
    | 1 => rw [supply];exact first _
    | m+2 =>
      let n := (m+2)/2
      let b := supply p (m+2-n)
      have i := (ih n (by omega)).carry (Standby.defer _ b)
      rw [stackEmpty] at i
      have a := i.after (ih (m+2-n) (by omega))
      rw [show n+(m+2-n)=m+2 by omega] at a
      rw [supply]
      exact a

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
