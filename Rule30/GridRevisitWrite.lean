import Rule30.GridRevisitReturn

/-!
A returning difference controls an actual conditional toggle.
One input toggles its incoming cell, the other holds it. A common
further tape choice sets the result of the toggle to either bit.
Whichever experiment had a different incoming cell, there remains
a witness on the new boundary for the next visit.
-/
namespace Rule30.Grid.Revisit

/-- First component chooses site 2 or 3. Second chooses the run that
toggles. These are properties of two physical runs, not inputs to them. -/
abbrev Port := Bool × Bool

def site (p : Port) : Int := if p.1 then 3 else 2
def onRow (p : Port) (x y : Row) := if p.2 then x else y
def offRow (p : Port) (x y : Row) := if p.2 then y else x
def edge (p : Port) (t : Nat) := site p-2-↑t

structure Open (p : Port) (x y : Row) (t : Nat) : Prop where
  read : run x t (site p)≠run y t (site p)
  onGate : door (run (onRow p x y) t) (site p)=true
  offGate : door (run (offRow p x y) t) (site p)=false

structure Stroke (p : Port) (x y : Row) (t : Nat) (d : Bool) : Prop extends Open p x y t where
  result : run (onRow p x y) (t+1) (site p-1)=d

variable {x y u v : Row} {p : Port} {t : Nat} {a : Int} {d : Bool}

theorem flow (x : Row) (t : Nat) (j : Int) :
    run x (t+1) (j-1)=(run x t (j-2) ^^ door (run x t) j) := by
  rw [run,step,show j-1-1=j-2 by omega,Int.sub_add_cancel]
  rfl

theorem Stroke.action (h : Stroke p x y t d) :
    let j := site p
    let w := onRow p x y
    let z := offRow p x y
    run w t (j-2)= !d ∧ run w (t+1) (j-1)=d ∧ run z (t+1) (j-1)=run z t (j-2) := by
  have e := h.result
  rw [flow,h.onGate,Bool.xor_true] at e
  refine ⟨?_,h.result,?_⟩
  · rw [←e,Bool.not_not]
  rw [flow,h.offGate,Bool.xor_false]

theorem Open.difference (h : Open p x y t) :
    door (run x t) (site p)≠door (run y t) (site p) := by
  have a := h.onGate
  have b := h.offGate
  unfold onRow at a
  unfold offRow at b
  cases e : p.2 <;> simp only [e,if_true,if_false,Bool.false_eq_true] at a b <;>
    rw [a,b] <;> decide

theorem Open.next (h : Open p x y t) : Live x y (edge p t) := by
  rcases inward h.difference with e|e
  · refine ⟨t,?_⟩
    rw [Ruler.frame,Ruler.frame,edge,Int.sub_add_cancel]
    exact e
  refine ⟨t+1,?_⟩
  rw [Ruler.frame,Ruler.frame,show edge p t+↑(t+1:Nat)=site p-1 by unfold edge;omega]
  exact e

theorem Open.preserve (h : Open p x y t) (r : Patch x y u v a) (l : a≤edge p t+1) :
    Open p u v t := by
  obtain ⟨s,z⟩ := r.stable t (site p) (by unfold edge at l;omega)
  obtain ⟨q,w⟩ := r.stable t (site p-1) (by unfold edge at l;omega)
  refine ⟨by rw [s,z];exact h.read,?_,?_⟩
  · have e := h.onGate
    cases f : p.2 <;> simp only [door,onRow,f,Bool.false_eq_true,if_true,if_false,s,z,q,w] at * <;>
      exact e
  have e := h.offGate
  cases f : p.2 <;> simp only [door,offRow,f,Bool.false_eq_true,if_true,if_false,s,z,q,w] at * <;>
    exact e

theorem Stroke.preserve (h : Stroke p x y t d) (r : Patch x y u v (edge p t)) :
    Stroke p u v t d := by
  obtain ⟨s,z⟩ := r.stable (t+1) (site p-1) (by unfold edge;omega)
  refine ⟨h.toOpen.preserve r (by omega),?_⟩
  have e := h.result
  cases f : p.2 <;> simp only [onRow,f,Bool.false_eq_true,if_true,if_false,s,z] at * <;> exact e

theorem Open.set (h : Open p x y t) (b : Bool) :
    ∃ u v, Patch x y u v (edge p t+1) ∧ Stroke p u v t b := by
  by_cases e : run (onRow p x y) (t+1) (site p-1)=b
  · exact ⟨x,y,Patch.keep _ _ _,h,e⟩
  have q := together x y (edge p t)
  refine ⟨_,_,q,h.preserve q (Int.le_refl _),?_⟩
  have a : onRow p (flip x (edge p t)) (flip y (edge p t))=flip (onRow p x y) (edge p t) := by
    unfold onRow
    split <;> rfl
  rw [a,show edge p t=site p-1-↑(t+1:Nat) by unfold edge;omega,reverses]
  exact (show ∀ a b : Bool,a≠b → (!a)=b by decide) _ _ e

theorem Live.stroke (h : Live x y a) (r : Shared x y) (start : Nat) (ask : Port → Bool) :
    ∃ u v t p, Patch x y u v a ∧ start≤t ∧ edge p t<a ∧ Stroke p u v t (ask p) := by
  obtain ⟨m,n,t,j,i,l,b,e,z⟩ := h.visit r start
  obtain ⟨w,q,f,g⟩ := select z
  let p : Port := (decide (j=3),door (run w t) j)
  have s : site p=j := by rcases b with rfl|rfl <;> rfl
  obtain ⟨c,k⟩ := f.stable t j (by omega)
  have o : Open p w q t := by
    have a : onRow p w q=if door (run w t) j then w else q := rfl
    have d : offRow p w q=if door (run w t) j then q else w := rfl
    refine ⟨by rw [s,c,k];exact z,?_,?_⟩ <;> rw [s] <;>
      simp only [a,d] <;> cases y0 : door (run w t) j <;>
      cases y1 : door (run q t) j <;> simp [y0,y1] at *
  obtain ⟨u,v,d,written⟩ := o.set (ask p)
  have small : edge p t<a := by rw [edge,s];omega
  exact ⟨u,v,t,p,(i.join f e).join d (by omega),l,small,written⟩

end Rule30.Grid.Revisit
