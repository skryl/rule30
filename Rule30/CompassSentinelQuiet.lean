import Rule30.CompassSentinelCode

/-!
A sentinel returns at the tail after one full phase cycle.
All intermediate tapes are nonempty and no intermediate state
can be marked.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sentinel

open Pulse (Word)
open Plan (Target)
open Seal (state consume)
open CTS (Config next)

theorem plus {p : CTS.Program} (x : Config p) (a b : Nat) :
    iterateSource next x (a+b)=iterateSource next (iterateSource next x a) b := by
  induction a generalizing x with
  | zero => simp [iterateSource]
  | succ a ih => rw [Nat.succ_add,iterateSource,ih];rfl

variable (p : Target)

def quiet (x : Config p.prog) (n : Nat) :=
  ∀ i<n, (iterateSource next x i).tape≠[] ∧ ¬p.marked (iterateSource next x i)

theorem prepend {x : Config p.prog} {n : Nat} (h : x.tape≠[]) (q : ¬p.marked x)
    (g : quiet p (next x) n) : quiet p x (n+1) := by
  intro i hi
  cases i with
  | zero => exact ⟨h,q⟩
  | succ i => exact g i (by omega)

theorem zero (j : Nat) (v : Word) :
    next (state p j (false::v))=state p (j+1) v := by
  rw [consume,show Bell.emit p j false=[] from rfl,List.append_nil]

theorem zeros (n j : Nat) (v : Word) :
    let x := state p j (List.replicate n false++v)
    iterateSource next x n=state p (j+n) v ∧ quiet p x n := by
  induction n generalizing j with
  | zero => exact ⟨rfl,by intro i h;omega⟩
  | succ n ih =>
    dsimp only
    rw [List.replicate_succ,List.cons_append,iterateSource,zero,
      show j+(n+1)=j+1+n by omega]
    refine ⟨(ih _).1,prepend _ (by simp [state]) (fun h => ?_) ?_⟩
    · have g := h.2
      simp [state] at g
    rw [zero];exact (ih _).2

theorem full (j : Nat) (v : Word) :
    state (target p) (j+2*p.prog.size) v=state (target p) j v := by
  have q : Bell.phase (target p) (j+2*p.prog.size)=Bell.phase (target p) j := by
    apply Fin.ext
    exact Nat.add_mod_right j (2*p.prog.size)
  rw [state,state,q]

theorem cycle (j : Nat) (v : Word) :
    let x := state (target p) (2*j) (flag p++v)
    iterateSource next x (2*p.prog.size)=state (target p) (2*j) (v++flag p) ∧
      quiet (target p) x (2*p.prog.size) := by
  have a := zeros (target p) (pad p) (2*j+1+1) (v++flag p)
  dsimp only at a ⊢
  rw [←total,flag,List.cons_append,List.cons_append]
  constructor
  · rw [iterateSource,zero,iterateSource,consume,replenish,List.append_assoc,a.1,
      show 2*j+1+1+pad p=2*j+2*p.prog.size by have := total p;omega,full]
    rfl
  refine prepend _ (by simp [state]) (fun h => ?_) ?_
  · have g := h.2;simp [state] at g
  rw [zero]
  refine prepend _ (by simp [state]) (fun h => odd p j h.1) ?_
  rw [consume,replenish,List.append_assoc]
  exact a.2

end Rule30.Rotor.Front.Pair.Compass.Sentinel
