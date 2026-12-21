import Rule30.BobbinLogicReturnCyclerTwinRoot

/-!
The necessary tail tests apply even to a single state with one
specified instruction. The implementation can give the other
state-symbol pairs arbitrary semantics.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act)
open Reel (ticks)
open Turing
set_option Elab.async false
set_option maxRecDepth 20000

def obligation (left : Bool) (r : Digit) (u : Tape) :=
  act u (act root (path left r))=required left r

theorem tail {left : Bool} {r : Digit} {k : Nat} {u w : Tape} (e : Legal r)
    (g : Lane left r (ticks 0 k++root++u) w) : obligation left r u := by
  have a : act (ticks 0 k) (path left r)=path left r := by
    clear g
    induction k with
    | zero => exact Action.none _
    | succ k ih =>
      change act ([0]++ticks 0 k) _=_
      rw [Action.append,(neutral left e).1,ih]
  have h := g.1
  rw [Action.append,Action.append,a] at h
  exact h

theorem writer {σ : Type} {p : Table σ} {u : Phase (Option σ) → Control}
    (h : passes p u) (s : σ) (m : p s false=some ⟨s,false,false⟩) :
    let f := profile (u (.head (some s) false))
    let g := profile (u (.take (some s)))
    ∃ k a b, f=ticks 0 k++root++a ∧ g=ticks 0 k++root++b ∧
      obligation true 0 a ∧ obligation true 2 a ∧
      obligation false 0 b ∧ obligation false 1 b := by
  have z := h.2 s
  have i (r : Fin 3) :
      Check true (mode true ⟨r.val,by omega⟩) ⟨r.val,by omega⟩
        (u (.head (some s) false)) (u (.take (some s))) := by
    have v := z.1 false r
    simp only [Turing.code,total,m,report,nextPhase,Bool.false_eq_true,if_false] at v
    exact v
  have t : Check false (mode false 0) 0 (u (.take (some s))) (u (.head (some s) false)) :=
    z.2.2 0
  have v : Check false (mode false 1) 1 (u (.take (some s))) (u (.head (some s) false)) :=
    z.2.2 1
  obtain ⟨k,a,b,x,y,_,_⟩ := drift (i 0) (i 2) t
  refine ⟨k,a,b,x,y,?_,?_,?_,?_⟩
  · apply tail (w:=profile (u (.take (some s)))) (k:=k) (by decide)
    rw [←x]
    exact necessary (i 0) (by decide)
  · apply tail (w:=profile (u (.take (some s)))) (k:=k) (by decide)
    rw [←x]
    exact necessary (i 2) (by decide)
  · apply tail (w:=profile (u (.head (some s) false))) (k:=k) (by decide)
    rw [←y]
    exact necessary t (by decide)
  · apply tail (w:=profile (u (.head (some s) false))) (k:=k) (by decide)
    rw [←y]
    exact necessary v (by decide)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
