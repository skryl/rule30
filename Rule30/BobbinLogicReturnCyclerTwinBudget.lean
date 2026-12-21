import Rule30.BobbinLogicReturnCyclerTwinEdges

/-! Uniform bound on the hidden population at the first register.
This applies even to arbitrarily long controllers, both for the
stopped state and for a rightward writer on a blank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Turing
set_option Elab.async false
set_option maxRecDepth 25000

structure Limits (c v : Control) : Prop where
  before : trail true 4 (profile c)≤6
  after : lead true 4 (back c)≤2
  take : measure false v≤measure true c
  total : measure true c≤8

theorem bound {signal : Bool} {c v : Control}
    (a : Check true (first signal 0) 0 c v)
    (b : Check true (first signal 1) 1 c v)
    (d : Check true (first signal 2) 2 c v)
    (k : Check false (Turing.pop false) 0 v c) : Limits c v := by
  have p := point k.1
  have t := takeLower k (point a.1)
  have u := pushLower a p
  have e : measure false v≤48 := by
    have i : measure true c=trail true 4 (profile c)+lead true 4 (back c) := rfl
    omega
  have i := leftLimit d p e
  have j := rightLimit b p e
  exact ⟨i,j,t,Nat.add_le_add i j⟩

variable {σ : Type} {p : Table σ} {u : Phase (Option σ) → Control}

theorem limited (h : passes p u) :
    Limits (u (.head none false)) (u (.take none)) :=
  bound (signal:=true) (h.1.1 false 0) (h.1.1 false 1) (h.1.1 false 2) (h.1.2.2 0)

theorem moving (h : passes p u) (s : σ) (m : p s false=some ⟨s,false,false⟩) :
    Limits (u (.head (some s) false)) (u (.take (some s))) := by
  have i (r : Fin 3) : Check true (first false ⟨r.val,by omega⟩) ⟨r.val,by omega⟩
      (u (.head (some s) false)) (u (.take (some s))) := by
    have z := (h.2 s).1 false r
    simp only [Turing.code,total,m,report,nextPhase,Bool.false_eq_true,if_false] at z
    exact z
  exact bound (signal:=false) (i 0) (i 1) (i 2) ((h.2 s).2.2 0)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
