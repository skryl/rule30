import Rule30.CompassRadixCompare

/-!
The programs are autonomous Rule 30 rows on the same board. A
single moving peer site at a common date supplies opposite signals.
One branch carries and one stays inside the first digit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix.Panel
open HeadContact (Stops)
open Ruler (frame)
variable (q : Panel)

theorem branch {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) :
    let a := q.row (fork 0 p x)
    let b := q.row (fork 1 p x)
    let v := rank 2 (0::p) (x+1)
    let t := q.span (fork 0 p x) v
    let u := rank 2 (1::p) (2*x+1)
    Stops a q.source (q.distance 0) ∧ Stops b q.source (q.distance 0) ∧
      q.peer a 0=true ∧ q.peer b 0=false ∧
      q.sample 0 1<q.last 0 ∧ q.last 0<t ∧
      q.crosses 2 a t 3=some true ∧ q.crosses 2 b (q.last 0) 3=some false ∧
      frame a t=q.row v ∧ frame b (q.last 0)=q.row u ∧
      registersUp v=⟨x+1,0⟩ ∧ registersUp u=⟨x,1⟩ := by
  obtain ⟨a,b,c,d⟩ := literal e
  obtain ⟨g,h⟩ := paths e
  obtain ⟨u,s⟩ := counter (w:=2) (by decide) (0::p) x
  obtain ⟨v,k⟩ := counter (w:=2) (by decide) (1::p) (2*x)
  rw [h] at v k
  have f : fork 0 p x=rank 2 (0::p) x := by rw [fork,Nat.one_mul]
  rw [f] at a c
  dsimp only
  rw [f]
  have z : q.span (rank 2 (1::p) (2*x)) (rank 2 (1::p) (2*x+1))=q.last 0 := by
    rw [k];exact q.outside b
  refine ⟨q.stop a,q.stop b,?_,?_,(q.window _).2.2,?_,?_,?_,
    q.done (step (by decide) _ _),?_,(compare p x).2.2⟩
  · rw [q.operand a,Gray.state,Gray.separated,c]
  · rw [q.operand b,Gray.state,Gray.separated,d]
  · rw [s,q.inside a u (by omega)]
    have := q.fastBound 0
    omega
  · rw [s,q.passed u,if_pos rfl,decide_eq_true g]
  · change q.crosses 2 (q.row (rank 2 (1::p) (2*x))) _ _=_
    rw [q.passed v,←k,z,if_pos rfl];rfl
  rw [←z];exact q.done (step (by decide) _ _)

theorem repeatBranch {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) (r : Nat) :
    let a := q.row (fork 0 p x)
    let b := q.row (fork 1 p x)
    let y := x+2*r
    let s := q.elapsed 2 (0::p) x (2*r)
    let t := q.elapsed 2 (1::p) (2*x) (4*r)
    q.returns 2 a (2*r) s ∧ q.returns 2 b (4*r) t ∧
      frame a s=q.row (fork 0 p y) ∧ frame b t=q.row (fork 1 p y) ∧
      q.peer (frame a s) 0=true ∧ q.peer (frame b t) 0=false := by
  have u := (q.reaches (w:=2) (by decide) (0::p) x (2*r)).2.2
  have v := (q.reaches (w:=2) (by decide) (1::p) (2*x) (4*r)).2.2
  rw [show 2*x+4*r=2*(x+2*r) by omega] at v
  have f (z : Nat) : fork 0 p z=rank 2 (0::p) z := by rw [fork,Nat.one_mul]
  have z := q.branch (recurring e r)
  rw [f] at z
  dsimp only
  rw [f,f]
  refine ⟨(q.exactReturns (by decide) _ _ _ _).mpr rfl,
    (q.exactReturns (by decide) _ _ _ _).mpr rfl,u,v,?_,?_⟩
  · rw [u];exact z.2.2.1
  change q.peer (frame (q.row (rank 2 (1::p) (2*x))) _) _=_
  rw [v];exact z.2.2.2.1

end Rule30.Rotor.Front.Pair.Compass.Radix.Panel
