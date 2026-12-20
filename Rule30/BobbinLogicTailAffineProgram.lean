import Rule30.BobbinLogicTailAffineTest
import Rule30.BobbinLogicTailTrioEnd

/-! The finite meeting test applied to source-program synthesis.
Each control state can use a different cursor, repeated unit and pair
of flanks. The target may have already advanced past the interface. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.AffineTest
open HiddenTile.Ivy.Fifo (line)
open Radix (Register)
open Trio (Site digit)
open Trio.Branch (Code Ends answer factor add)
set_option Elab.async false

def Agree (x y : Register) :=
  ∀n,∃i j,turns (Radix.input x n) i=turns (Radix.input y n) j

def Certified (x y : Register) :=
  ∃t choices,(∀p∈choices,p.1≤t ∧ p.2≤t) ∧ check x y choices t=true

theorem agrees {x y : Register} (g : Certified x y) : Agree x y := by
  obtain ⟨t,choices,b,r⟩ := g
  intro n
  obtain ⟨p,_,z⟩ := (checked b).mp r n
  exact ⟨p.1,p.2,z⟩

theorem fixed (v : Bool) (t : Nat) :
    turns (Trio.board (answer v) 0) t=Trio.board (answer v) 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [turns,ih];cases v <;> rfl

def stop (b : Bool) : Register := ⟨0,[],[],answer b⟩

theorem stopAt (b : Bool) (n : Nat) :
    Radix.input (stop b) n=Trio.board (answer b) 0 := by
  have e : Action.rep [] n=[] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Action.rep,ih];rfl
  rw [Radix.input,stop]
  simp only [e]
  rfl

variable {σ : Type} (D : σ → Code) (N : σ → Site → σ) (T : σ → Site → Bool)
  (r : σ → Register)

def before (s : σ) (i : Site) := Radix.regroup (r s) 5 (digit i)

def after (s : σ) (i : Site) :=
  match D s i with
  | none => stop (T s i)
  | some o => Radix.regroup (r (N s i)) (factor (some o)) (add (some o))

def Realizes := ∀s i,Agree (before r s i) (after D N T r s i)

variable {D N T r} {d n : Nat} {s : σ} {v : Bool}

theorem start (r : σ → Register) (s : σ) (i : Site) (n : Nat) :
    Radix.input (r s) (5*n+digit i)=Radix.input (before r s i) n := by
  rw [Nat.add_comm,Radix.regroup.exact];rfl

/-- Joining a later point of the target trajectory suffices. Passing
the stopping state still leaves that same stopping state. -/
theorem reach (g : Realizes D N T r) (h : Ends D N T d s n v) :
    ∃t,turns (Radix.input (r s) n) t=Trio.board (answer v) 0 := by
  induction h with
  | @stop d s i n e =>
    obtain ⟨k,j,q⟩ := g s i n
    rw [after,e] at q
    refine ⟨k,?_⟩
    rw [start,q]
    exact (congrArg (fun y => turns y j) (stopAt _ _)).trans (fixed _ _)
  | @step d s i n v o e _ ih =>
    obtain ⟨k,j,q⟩ := g s i n
    obtain ⟨t,m⟩ := ih
    have z : Radix.input (after D N T r s i) n=
        Radix.input (r (N s i)) (Factor.eval o n) := by
      rw [after,e]
      change Radix.input (Radix.regroup _ _ _) _=_
      rw [←Radix.regroup.exact,Nat.add_comm];rfl
    refine ⟨k+t,?_⟩
    rw [start,turns.add,q,z,←turns.add,Nat.add_comm j t,turns.add,m,fixed]

theorem verdict (g : Realizes D N T r) (h : Ends D N T d s n v) :
    (∃t,line Bobbin.source (Radix.tape (r s) n) t=[]) ↔ v=true := by
  obtain ⟨t,z⟩ := reach g h
  have m := Trio.Branch.iff_answer (c:=answer v) (n:=0) (v:=v) ⟨0,rfl⟩
  rw [Fifo.halt,Trio.tape,Energy.install] at m
  rw [Radix.verdict,Suffix.preserve z]
  exact m

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.AffineTest
