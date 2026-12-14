import Rule30.TransitSweepCarry
import Rule30.TransitWakeEdit

/-!
The isolated-control experiment is a causal diagnostic. It is not an
instruction in the scan. At first contact a single control edit changes
one of the receiver's equal pulse cells. In the even separation case
it changes the cell directly used for the write. In the odd case it
changes its twin and disturbs the guard instead.
-/
namespace Rule30.Transit.Sweep
open Carrier (ray)
open Wake (edit)

theorem spread (x : Row) (j : Int) (t : Nat) :
    Rightmost (ray (edit x j) t) (ray x t) (j+2*t) := by
  have h := (edit.front x j).after t
  constructor
  · rw [ray,ray,show j+2*t-t=j+t by omega]
    exact h.1
  exact fun _ l => h.2 _ (by omega)

theorem isolated (d : Device) (n q : Nat) :
    let t := moment d n q
    let j := address d n
    let k := address d (n+1)
    let s := flight d n
    let x := ray d.row t
    let y := edit x j
    let p := (gate d n).pulse (bank d n q 0) (bank d n q 1)
    let z := output d n q
    ray x s (k-3)=p ∧ ray x s (k-2)=p ∧ ray x (s+1) k=z ∧
      (∀ v, v≤s → ∀ l, k-1≤l → ray y v l=ray x v l) ∧
      ((j+2*s=k-2 ∧ ray y s (k-2)= !p ∧ ray y (s+1) k= !z) ∨
       (j+2*s=k-3 ∧ ray y s (k-3)= !p ∧ ray y s (k-2)=p ∧
         ray y (s+1) (k-1)=true ∧ ray y (s+1) k=z)) := by
  let j := address d n
  let k := address d (n+1)
  let s := flight d n
  let x := ray d.row (moment d n q)
  let p := (gate d n).pulse (bank d n q 0) (bank d n q 1)
  let z := output d n q
  obtain ⟨u,v,_,_⟩ := transmitted (start.ready d n) q
  have t : ray x s (k-3)=p := by
    unfold x
    rw [← Carrier.add]
    exact u.trans (physical_gate d n q)
  have h : ray x s (k-2)=p := by
    unfold x
    rw [← Carrier.add]
    exact v.trans (physical_gate d n q)
  have a : ray x (s+1) k=z := by
    unfold x
    rw [← Carrier.add,← Nat.add_assoc]
    exact (answer (start.ready d n) q).symm
  have e : j+2*s=k-2 ∨ j+2*s=k-3 := flight.exact d n
  have g := spread x j s
  have f := spread x j (s+1)
  unfold Rightmost at g f
  have op : ∀ a b : Bool, a≠b → a= !b := by decide
  refine ⟨t,h,a,fun r l i lo => (spread x j r).2 i (by omega),?_⟩
  rcases e with eq|eq
  · left
    rw [eq,h] at g
    rw [show j+2*↑(s+1:Nat)=k by omega,a] at f
    exact ⟨eq,op _ _ g.1,op _ _ f.1⟩
  right
  rw [eq,t] at g
  rw [show j+2*↑(s+1:Nat)=k-1 by omega] at f
  have guard : ray x (s+1) (k-1)=false := by
    have b := (d.stable (i:=level (n+1)) (t:=moment d n q)
      (Nat.le_trans (start.ready d n) (Nat.le_add_right ..))).guard (s+1)
    exact b
  have c := f.1
  rw [guard] at c
  exact ⟨eq,op _ _ g.1,(g.2 _ (by omega)).trans h,
    op _ _ c,(f.2 _ (by omega)).trans a⟩

end Rule30.Transit.Sweep
