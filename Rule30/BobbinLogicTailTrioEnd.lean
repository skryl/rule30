import Rule30.BobbinLogicTailTrioBranch
import Rule30.ForwardLoomBobbinSuffixInput

/-! A depth budget supplies one common initial program. Any supported
computation reaching a stop instruction within the budget yields an
all-time binary-source result. No runtime checks or edits are used. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Branch
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def answer (v : Bool) : Tape := if v then [] else [0]

theorem iff_answer {c : Tape} {n : Nat} {v : Bool}
    (h : ∃t,turns (board c n) t=board (answer v) 0) :
    (∃t,line Bobbin.source (tape c n) t=[]) ↔ v=true := by
  obtain ⟨t,g⟩ := h
  rw [Fifo.halt,tape,Energy.install]
  apply (Suffix.preserve g).trans
  cases v
  · have l (k : Nat) : turns (board (answer false) 0) k=board (answer false) 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [turns,ih];rfl
    constructor
    · rintro ⟨k,e⟩
      rw [l] at e
      exact False.elim ((show (board (answer false) 0).ones≠[] by decide) e)
    intro e
    contradiction
  exact ⟨fun _ => rfl,fun _ => ⟨0,rfl⟩⟩

variable {σ : Type} (D : σ → Code) (N : σ → Site → σ) (T : σ → Site → Bool)

def compile : Nat → σ → Tape
  | 0,_ => [0]
  | k+1,s => install (D s) fun i =>
      if (D s i).isSome then compile k (N s i) else answer (T s i)

inductive Ends : Nat → σ → Nat → Bool → Prop
  | stop {k : Nat} {s : σ} {i : Site} {n : Nat} (h : D s i=none) :
      Ends (k+1) s (5*n+digit i) (T s i)
  | step {k : Nat} {s : σ} {i : Site} {n : Nat} {v : Bool} {o : Factor.Op}
      (h : D s i=some o) (p : Ends k (N s i) (Factor.eval o n) v) :
      Ends (k+1) s (5*n+digit i) v

variable {D N T} {k n : Nat} {s : σ} {v : Bool}

theorem visit (h : Ends D N T k s n v) :
    ∃t,turns (board (compile D N T k s) n) t=board (answer v) 0 := by
  induction h with
  | @stop k s i n h =>
    refine ⟨duration (D s),?_⟩
    rw [compile,run (prepared _ _) i n,h]
    rfl
  | @step k s i n v o h _ ih =>
    obtain ⟨t,z⟩ := ih
    refine ⟨duration (D s)+t,?_⟩
    rw [turns.add,compile,run (prepared _ _) i n,h]
    exact z

theorem halts (h : Ends D N T k s n v) :
    (∃t,line Bobbin.source (tape (compile D N T k s) n) t=[]) ↔ v=true :=
  iff_answer (visit h)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Branch
