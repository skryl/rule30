import Rule30.ForwardChainHandoff
import Rule30.TwinRelayStream

/-!
The infinite stock is defined by finite prefixes. The two pairs and
the delay length of every instruction are independent. One inverse
scan uncovers the next instruction. The transition also holds after
a change confined to the selected-result cell.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan RingScan.Carry

structure Command where
  data : Cell
  gap : Nat
  deriving DecidableEq, Repr

def Command.width (m : Command) := stride m.gap
abbrev Program := Nat → Command
def tail (p : Program) : Program := fun i => p (i+1)
def shift (p : Program) (n : Nat) : Program := fun i => p (n+i)

def attach (c : Command) := put (code c.data c.gap) c.width

def part (p : Program) : Nat → Tape
  | 0 => dark
  | n+1 => attach (p 0) (Loop.back cold (part (tail p) n))

def stream (p : Program) : Tape := fun i => part p (i+1) i

variable {x y : Tape} {p q : Program} {i n : Nat}

theorem width_bound (m : Command) : 89≤m.width := by unfold Command.width stride;omega

theorem stable (c : Command) (h : ∀ j<n,x j=y j) (a : i<n+c.width) :
    attach c (Loop.back cold x) i=attach c (Loop.back cold y) i := by
  rw [attach,put,put]
  split
  · rfl
  exact Loop.back_local _ (fun _ _ _ => h _ (by omega))

theorem part_stable (p : Program) (n m : Nat) (a : n≤m) (j : Nat) (b : j<89*n) :
    part p m j=part p n j := by
  induction n generalizing p m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [part,part]
      have z := width_bound (p 0)
      exact stable _ (ih _ _ (by omega)) (by omega)

theorem generated (p : Program) (n j : Nat) (h : j<89*n) :
    stream p j=part p n j := by
  by_cases a : n≤j+1
  · exact part_stable _ _ _ a _ h
  exact (part_stable _ (j+1) n (by omega) j (by omega)).symm

theorem expansion (p : Program) :
    stream p=attach (p 0) (Loop.back cold (stream (tail p))) := by
  funext i
  rw [generated p (i+2) i (by omega),part]
  exact stable _ (n:=89*(i+1)) (fun j h => (generated _ _ _ h).symm) (by omega)

theorem rest (p : Program) (j : Nat) :
    stream p ((p 0).width+j)=Loop.back cold (stream (tail p)) j := by
  rw [expansion p,attach,put,if_neg (by omega),Nat.add_sub_cancel_left]

theorem beginning (p : Program) (j : Nat) (h : j<(p 0).width) :
    stream p j=code (p 0).data (p 0).gap j := by
  rw [expansion p,attach,put,if_pos h]

theorem at_zero (p : Program) : shift p 0=p := by funext j;rw [shift,Nat.zero_add]

theorem after (p : Program) (n : Nat) : tail (shift p n)=shift p (n+1) := by
  funext j
  rw [shift,tail,shift,show n+1+j=n+(j+1) by omega]

theorem suffix (p : Program) (n : Nat) :
    stream (shift p n)=attach (p n) (Loop.back cold (stream (shift p (n+1)))) := by
  rw [expansion (shift p n),after]
  rfl

def seed (p : Program) (s : Bool) : Tape := put (marker s) 6 (stream p)

structure Entry (x : Tape) (i : Nat) (s : Bool) (p : Program) : Prop where
  start : ∃ u,along x i=enter s u
  supplies : Loop.drop x i=stream p

variable {s : Bool}

theorem first_entry (s : Bool) (p : Program) : Entry (seed p s) 6 s p := by
  refine ⟨initial (fun j h => ?_),?_⟩
  · rw [seed,put,if_pos h]
  funext j
  rw [Loop.drop,seed,put,if_neg (by omega),Nat.add_sub_cancel_left]

theorem Entry.block (e : Entry x i s p) :
    Block x i (p 0).gap (p 0).data s :=
  ⟨e.start,fun j t => (congrFun e.supplies j).trans (beginning _ _ t)⟩

theorem Entry.substitute (e : Entry x i s p) (v : Bool) :
    Entry (relay x i v) (i+(p 0).width) v (tail p) := by
  have a := e.supplies
  rw [expansion p] at a
  exact ⟨e.block.beyond v,e.block.restore v (suffix_put a)⟩

theorem Entry.transfer (e : Entry x i s p) :
    Entry (scan x) (i+(p 0).width) ((p 0).data.eval s) (tail p) := by
  have a := e.substitute ((p 0).data.eval s)
  rw [e.block.default.2] at a
  exact a

end Rule30.Twin.Dual.Chain
