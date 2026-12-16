import Rule30.HiddenTileHollyFourFifoDemo

/-! For every finite instruction list, including those longer than
the early-word exclusion bound, two inputs to a common controller
are indistinguishable at the sensor until the actual test result. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Fifo
open Fir (view view_run)
open Recurrent (frame)

variable {x z : Row} {u w v : Nibble} {p : List Op} {o : Op} {t : Nat}

theorem Prepared.tail (g : Prepared x (o::p) u v) :
    Prepared (run x 650) p (next o u) v := by
  have a := step (o:=o) (y:=control p v) g
  have e : frame (view x (origin (o::p))) 50=view (run x 650) (origin p) := by
    funext j;rw [frame,view_run,view,view,origin,origin,List.length_cons];congr 1 <;> omega
  rw [e] at a
  exact a

theorem Prepared.short (g : Prepared x p u v) (h : Prepared z p w v) (l : t≤650) :
    run x t sensor=run z t sensor := by
  have a := Home.sameWest g.base h.base (j:=sensor-origin p) (t:=t)
    (by unfold sensor origin;omega)
  rwa [view_run,view_run,view,view,show origin p+(sensor-origin p)=sensor by omega] at a

theorem Prepared.early (g : Prepared x p u v) (h : Prepared z p w v) (l : t<ticks p) :
    run x t sensor=run z t sensor := by
  induction p generalizing x z u w t with
  | nil => exact g.short h (by change t<273 at l;omega)
  | cons o p ih =>
    by_cases a : t≤650
    · exact g.short h a
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 650≤t by omega)
    rw [run_add,run_add z]
    exact ih g.tail h.tail (by unfold ticks at *;rw [List.length_cons] at l;omega)

theorem Prepared.pulse (g : Prepared x p u v) (k : Nat) :
    run x (ticks p+mark k) sensor=decide (execute p u≠v) := by
  rw [run_add,g.result.pulse,still]
  by_cases e : execute p u=v <;> simp [answer,e]

theorem Prepared.compare (g : Prepared x p u v) (h : Prepared z p w v) (t : Nat) :
    run x t sensor≠run z t sensor ↔
      (∃k,t=ticks p+mark k) ∧ decide (execute p u≠v)≠decide (execute p w≠v) := by
  constructor
  · intro e
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le
      (Nat.le_of_not_lt (fun q => e (g.early h q)))
    have m := e
    rw [run_add,run_add z] at m
    have a := ((g.result.compare h.result r).mp m).1
    have eq : r=mark (r/period) := by
      have f := Nat.div_add_mod r period
      rw [a] at f
      exact f.symm
    rw [eq,g.pulse,h.pulse] at e
    exact ⟨⟨r/period,by rw [←eq]⟩,e⟩
  rintro ⟨⟨k,rfl⟩,e⟩
  rwa [g.pulse,h.pulse]

end Rule30.HiddenTile.Holly.Home.Four.Fifo
