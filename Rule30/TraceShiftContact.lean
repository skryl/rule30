import Rule30.TraceShiftFront

/-!
For a perturbation invading the western background arbitrarily far,
first contact is defined without choosing a propagation speed.
It is the first change at the two physical rays just above the cut.
-/
namespace Rule30.TraceShift
open Ruler (frame)
open Quad.Glider.Courier (tick)

def Crosses (x y : Row) := ∀ j, Disturbed x y j

structure First (x y : Row) (a : Int) (T : Nat) : Prop where
  positive : 0<T
  quiet : Quiet x y a T
  hit : ∃ i≤a+2, frame x T i≠frame y T i

variable {x y : Row} {a b : Int} {u v : Nat}

theorem First.order (e : First x y a u) (f : First x y b v) (l : a≤b) :
    v≤u := by
  obtain ⟨i,k,h⟩ := e.hit
  exact Nat.le_of_not_lt fun w => h (f.quiet u w i (by omega))

theorem First.at_cut (e : First x y a u) :
    frame x u (a+1)≠frame y u (a+1) ∨ frame x u (a+2)≠frame y u (a+2) := by
  obtain ⟨i,k,h⟩ := e.hit
  by_cases r : i=a+2
  · exact Or.inr (r ▸ h)
  by_cases s : i=a+1
  · exact Or.inl (s ▸ h)
  cases u with
  | zero => exact False.elim (Nat.lt_irrefl _ e.positive)
  | succ u =>
    exfalso
    apply h
    rw [Ruler.add,Ruler.add y,tick,tick,e.quiet u (by omega) i (by omega),
      e.quiet u (by omega) (i+1) (by omega),e.quiet u (by omega) (i+2) (by omega)]

theorem first_event {P : Nat → Prop} {t : Nat} (h : P t) :
    ∃ n, P n ∧ ∀ k<n, ¬P k := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : ∃ k<t, P k
    · obtain ⟨k,g,v⟩ := l
      exact ih k g v
    exact ⟨t,h,fun k g p => l ⟨k,g,p⟩⟩

theorem initial (g : Crosses x y) (w : ∀ i≤a+2, x i=y i) :
    ∃ n, First x y a n := by
  obtain ⟨u,h⟩ := g (a+2)
  obtain ⟨n,f,l⟩ := first_event (P:=fun t => ∃ i≤a+2, frame x t i≠frame y t i) h
  refine ⟨n,?_,?_,f⟩
  · cases n with
    | succ n => omega
    | zero =>
      rw [Ruler.origin,Ruler.origin] at f
      obtain ⟨i,h,e⟩ := f
      exact False.elim (e (w i h))
  intro t ht i hi
  exact Classical.byContradiction fun h => l t ht ⟨i,hi,h⟩

def cut (a : Int) (q k : Nat) := a-↑(k*q:Nat)

theorem series (g : Crosses x y) (w : Together x y) (q : Nat) :
    ∃ a : Int, ∃ T : Nat → Nat, ∀ k, First x y (cut a q k) (T k) := by
  obtain ⟨a,h⟩ := w
  have f (k : Nat) : ∃ n, First x y (cut (a-2) q k) n :=
    initial g (fun i hi => h i (by unfold cut at hi;omega))
  exact ⟨a-2,fun k => Classical.choose (f k),fun k => Classical.choose_spec (f k)⟩

end Rule30.TraceShift
