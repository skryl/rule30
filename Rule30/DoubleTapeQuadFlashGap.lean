import Rule30.DoubleTapeQuadFlash

/-!
A 4585-tick exclusion radius on either side of every occurrence.
This covers all times between consecutive 9170-tick byte returns.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
open Ruler Routing.Op Watch Lens
set_option Elab.async false

variable {x y : Row} {j : Int} {q r : State} {t u n : Nat}

theorem project (e : ∀ i≥(-4660:Int),x (i-675)=y i) (lo : -4660+(t:Int)≤j) :
    run x t (j-675)=run y t j := by
  have h : ∀ i≥(-4660:Int),shift x (-675) i=y i := e
  have a := Ruler.same h t (j-t) (by omega)
  rwa [move,shift,frame,frame,show j-t+ -675+↑t=j-675 by omega,Int.sub_add_cancel] at a

theorem Seen.gap (a : Seen x q) (b : Seen (run x t) r) (l : t≤4585) : t=0 := by
  obtain ⟨v,h,_,e⟩ := a.view
  by_cases early : t≤3840
  · obtain ⟨z,g,_,c⟩ := b.view
    apply h.gap g
    intro j lo
    rw [←c _ (by omega),project e (by omega)]
  exfalso
  apply b.not_stock
  refine ⟨95+(-75-(t:Int))+11*t,?_⟩
  intro i hi
  have bounds (s : State) : wait s≤88 ∧ 645≤place s := by decide +revert +kernel
  obtain ⟨u,w⟩ := bounds q
  rw [show (-750:Int)+i= -75+i-675 by omega,project e (by omega),
    clipped (a:=t/10+1) h (by omega) (by omega) (by omega),stock]
  exact bit.same (by omega)

theorem Seen.window (h : Seen (run x t) q) (lo : t≤u+4585) (hi : u≤t+4585) :
    (alarm r).fires (run x u) ↔ u=t ∧ q=r := by
  rw [fires]
  constructor
  · intro b
    have a : u=t := by
      by_cases l : t≤u
      · have g : Seen (run (run x t) (u-t)) r := by
          rw [←run_add,Nat.add_sub_of_le l]
          exact b
        have := h.gap g (by omega)
        omega
      have g : Seen (run (run x u) (t-u)) q := by
        rw [←run_add,Nat.add_sub_of_le (by omega)]
        exact h
      have := b.gap g (by omega)
      omega
    subst u
    exact ⟨rfl,h.unique b⟩
  rintro ⟨rfl,rfl⟩
  exact h

theorem Seen.travel (h : Seen x q) (n : Nat) (l : 375≤n) (m : n≤460) :
    ∃ (a : Nat) (j : Int), 35+10*n≤a ∧ a≤88+10*n ∧ -756+(n:Int)≤j ∧ j≤ -731+n ∧
      ¬Stripe (run x a) j 9 := by
  obtain ⟨y,b,_,e⟩ := h.view
  let a := wait q+10*n
  let k := -810+(place q:Int)-9*n
  let j := k-4+a-675
  have z : 35+10*n≤a ∧ a≤88+10*n ∧ -756+(n:Int)≤j ∧ j≤ -731+n := by
    have bounds (s : State) : 35≤wait s ∧ wait s≤88 ∧
        733≤wait s+place s ∧ wait s+place s≤758 := by decide +revert +kernel
    have := bounds q
    unfold j k a
    omega
  have lane := (b.lane.right n).1
  rw [←Ruler.add] at lane
  refine ⟨a,j,z.1,z.2.1,z.2.2.1,z.2.2.2,reject (a:=282) ?_ (by decide +kernel)⟩
  intro i hi
  rw [show j+i=k-4+i+a-675 by unfold j;omega,project e (by omega)]
  exact Lens.head lane i hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
