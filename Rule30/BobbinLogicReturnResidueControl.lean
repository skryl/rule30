import Rule30.BobbinLogicReturnResidue

/-! A guarded program may choose its opcode and both live and
terminal targets from a congruence of the current population.
This compiler moves that congruence to a finite product of states.
It consumes exactly the same number of three-way calls. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Residue
open HiddenTile.Ivy.Fifo (line)
open Tail Trio
set_option Elab.async false

structure Table (m : Modulus) (σ : Type) where
  op : σ → Fin m.q → Site → Option Factor.Op
  next : σ → Fin m.q → Site → σ
  answer : σ → Fin m.q → Site → Bool

namespace Table
variable {m : Modulus} {σ : Type} (g : Table m σ)

abbrev State (m : Modulus) (σ : Type) := σ × Fin m.q

def code (p : State m σ) := g.op p.1 p.2

def target (p : State m σ) (i : Site) : State m σ :=
  match g.code p i with
  | none => p
  | some o => (g.next p.1 p.2 i, m.update p.2 i o)

def terminal (p : State m σ) := g.answer p.1 p.2

/-- The specification is allowed a direct observation of n mod q. -/
inductive Guarded : Nat → σ → Nat → Bool → Prop
  | stop {k : Nat} {s : σ} {i : Site} {x : Nat}
      (h : g.op s (m.reduce (5*x+digit i)) i=none) :
      Guarded (k+1) s (5*x+digit i) (g.answer s (m.reduce (5*x+digit i)) i)
  | step {k : Nat} {s : σ} {i : Site} {x : Nat} {v : Bool} {o : Factor.Op}
      (h : g.op s (m.reduce (5*x+digit i)) i=some o)
      (a : Guarded k (g.next s (m.reduce (5*x+digit i)) i) (Factor.eval o x) v) :
      Guarded (k+1) s (5*x+digit i) v

abbrev Plain := Trio.Branch.Ends g.code g.target g.terminal

variable {g} {k n : Nat} {s : σ} {v : Bool}

theorem translate (h : g.Guarded k s n v) : g.Plain k (s,m.reduce n) n v := by
  induction h with
  | stop h => exact .stop h
  | @step k s i x v o h _ ih =>
    apply Trio.Branch.Ends.step (D:=g.code) (N:=g.target) (T:=g.terminal)
      (s:=(s,m.reduce (5*x+digit i))) (i:=i) (o:=o) h
    rw [target,code]
    dsimp only
    rw [h]
    dsimp only
    rw [m.correct x i o]
    exact ih

theorem reflect {p : State m σ} (h : g.Plain k p n v) (a : p.2=m.reduce n) :
    g.Guarded k p.1 n v := by
  induction h with
  | @stop k p i x h =>
    rw [code,a] at h
    rw [terminal,a]
    exact .stop h
  | @step k p i x v o h _ ih =>
    rw [code] at h
    rw [target,code,h,a] at ih
    dsimp only at ih
    rw [m.correct x i o] at ih
    rw [a] at h
    exact .step h (ih rfl)

theorem exact {p : State m σ} (e : p.2=m.reduce n) :
    g.Plain k p n v ↔ g.Guarded k p.1 n v := by
  refine ⟨fun h => reflect h e,fun h => ?_⟩
  have t := translate h
  rw [←e] at t
  exact t

/-- The starting residue is supplied once. In particular this is one
controller for all populations of a given congruence and depth. -/
theorem source {r : Fin m.q} (a : r=m.reduce n) (h : g.Guarded k s n v) :
    (∃u,line Bobbin.source
      (Trio.tape (Trio.Branch.compile g.code g.target g.terminal k (s,r)) n) u=[]) ↔ v=true :=
  Trio.Branch.halts ((exact (g:=g) (p:=(s,r)) a).mpr h)

end Table
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Residue
