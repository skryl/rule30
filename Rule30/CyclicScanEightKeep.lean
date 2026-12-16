import Rule30.CyclicScanEightGrow

/-! Each generated block discloses both the incoming prefix bit and the original data. The nonlinear growing trajectory is injective at every depth, and exact binary command counts follow from each live gating decision. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

namespace Grow


theorem expose (q : Bool) (z : Cell) :
    block q z=mask q z :: (q,true) :: (!q,true) :: (bonus z).map (mask q) := by
  cases q <;> rfl

theorem unmask (q : Bool) (z : Cell) : mask q (mask q z)=z := by
  rcases z with ⟨a,b⟩
  cases q <;> cases a <;> rfl

theorem retained {q r : Bool} {u v : Tape}
    (h : walk table q u=walk table r v) : q=r ∧ u=v := by
  induction u generalizing q r v with
  | nil =>
    cases v with
    | nil => exact ⟨congrArg Prod.fst h,rfl⟩
    | cons y v =>
      have e := congrArg Prod.snd h
      rw [opening,expose,List.cons_append] at e
      contradiction
  | cons x u ih =>
    have e := congrArg Prod.snd h
    rw [opening] at e
    cases v with
    | nil =>
      rw [expose,List.cons_append] at e
      contradiction
    | cons y v =>
      rw [opening] at e
      have j := e
      rw [expose,expose,List.cons_append,List.cons_append,List.cons_append,
        List.cons_append,List.cons_append] at j
      have f := List.cons.inj j
      have t : q=r := congrArg Prod.fst (List.cons.inj f.2).1
      subst r
      have l := congrArg (mask q) f.1
      rw [unmask,unmask] at l
      subst y
      have g : walk table (q ^^ active x) u=walk table (q ^^ active x) v := by
        apply Prod.ext
        · have r := congrArg Prod.fst h
          exact r
        exact List.append_cancel_left e
      exact ⟨rfl,congrArg (List.cons x) (ih g).2⟩

theorem injective (n : Nat) {s t : State} (h : orbit s n=orbit t n) : s=t := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have g := retained (q:=(orbit s n).1) (r:=(orbit t n).1)
      (u:=(orbit s n).2) (v:=(orbit t n).2) h
    exact ih (Prod.ext g.1 g.2)

theorem charged (b : Bool) (w : Tape) :
    (tape b (relay table w)).length=24*w.length+12*count w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [relay,List.flatMap_cons,←relay,tape,List.flatMap_append,List.length_append,←tape,←tape,
      ih,List.length_cons,count]
    have e : (tape b (issue table z)).length=24+12*(if active z then 1 else 0) := by
      change (input b (active z,children z)).length=_
      rw [width]
      dsimp only [children,bonus]
      split <;> rfl
    rw [e]
    omega

theorem dateStep (b : Bool) (s : State) (n : Nat) :
    date machine b s (n+2)=date machine b s (n+1)+
      (24*(orbit s n).2.length+12*count (orbit s n).2) := by
  have h := full machine b s n
  dsimp only at h
  rw [date,Code.source,matchOrbit] at h
  rw [date,Code.elapsed,h]
  exact congrArg (fun k => date machine b s (n+1)+k)
    (charged (!(side b n)) (orbit s n).2)

end Grow

end Rule30.CyclicScan.Coupled
