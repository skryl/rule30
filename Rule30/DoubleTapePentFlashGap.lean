import Rule30.DoubleTapePentFlash

/-!
Timing radius independent of the queried label and the device.
The seven-bit seam alone is absent from period-101 stock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Ruler Routing.Op Watch
set_option Elab.async false

variable {x y : Row} {j : Int} {q r : State} {k t u : Nat}

theorem project (e : ∀ i≥(-4440:Int),x (i-drift k)=y i) (lo : -4440+(t:Int)≤j) :
    run x t (j-drift k)=run y t j := by
  have h : ∀ i≥(-4440:Int),shift x (-↑(drift k)) i=y i := e
  have a := Ruler.same h t (j-t) (by omega)
  rwa [move,shift,frame,frame,show j-t+ -↑(drift k)+↑t=j-drift k by omega,Int.sub_add_cancel] at a

theorem Seen.gap (a : Seen k x q) (b : Seen k (run x t) r) (l : t≤4379) : t=0 := by
  obtain ⟨v,h,e⟩ := a.view
  by_cases early : t≤3620
  · obtain ⟨z,g,c⟩ := b.view
    apply h.gap g.toBurst
    intro j lo
    rw [←c _ (by omega),project e (by omega)]
  exfalso
  apply b.not_stock (95+(-61-(t:Int))+11*t)
  intro i
  have bounds (s : State) : wait s≤158 ∧ 7242≤10*place s+9*wait s := by
    decide +revert +kernel
  obtain ⟨u,w⟩ := bounds q
  rw [project e (by omega),clipped h.toBurst (by omega) (by omega),stock]
  exact bit.same (by omega)

theorem Seen.window (h : Seen k (run x t) q) (lo : t≤u+4379) (hi : u≤t+4379) :
    (alarm k r).fires (run x u) ↔ u=t ∧ q=r := by
  rw [fires]
  constructor
  · intro b
    have a : u=t := by
      by_cases l : t≤u
      · have g : Seen k (run (run x t) (u-t)) r := by
          rw [←run_add,Nat.add_sub_of_le l]
          exact b
        have := h.gap g (by omega)
        omega
      have g : Seen k (run (run x u) (t-u)) q := by
        rw [←run_add,Nat.add_sub_of_le (by omega)]
        exact h
      have := b.gap g (by omega)
      omega
    subst u
    exact ⟨rfl,h.unique b⟩
  rintro ⟨rfl,rfl⟩
  exact h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
