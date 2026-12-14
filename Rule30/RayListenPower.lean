import Rule30.RayListenDecode

/-!
A fixed cell has the distinguishing power of every possible receiver
to the left of this source. The same 2p-tick window works for all
pairs of sources. Address zero is the start of the installed source.
-/
namespace Rule30.Listen
open Ruler (frame)
open Transit.West (trace attach supplies tick)

variable {x y : Row} {j k : Int} {p : Nat}

def load (v x : Row) (j : Int) := attach 0 v x j

def Indistinguishable (x : Row) (j : Int) (y : Row) (k : Int) :=
  ∀ (v : Row) (t : Nat) (d : Int), d<0 →
    frame (load v x j) t d=frame (load v y k) t d

theorem installed (v x : Row) (j : Int) (t : Nat) (i : Int) (l : 0≤i) :
    frame (load v x j) t i=frame x t (j+i) := by
  simpa only [load,Int.zero_add] using (supplies 0 v x j).after t i l

theorem changes (v x : Row) (j : Int) :
    change (record (load v x j) 0)=change (record x j) := by
  funext t
  rw [action,action,installed v x j t _ (by decide),installed v x j t _ (by decide)]
  simp

/-- Equality on one fixed record decides the behavior of every
receiver, even for queries made arbitrarily far into the future. -/
theorem complete (h : Clock x j p) (g : Clock y k p) :
    Same p (record x j) (record y k) ↔ Indistinguishable x j y k := by
  constructor
  · intro e v t
    have f := (same_iff h g).1 e
    induction t with
    | zero => intro i l; simp [Ruler.origin,load,attach,l]
    | succ t ih =>
      have agree (i : Int) (a : i≤1) :
          frame (load v x j) t i = frame (load v y k) t i := by
        by_cases neg : i<0
        · exact ih i neg
        rw [installed _ _ _ _ _ (by omega),installed _ _ _ _ _ (by omega)]
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
        · simpa using (Prod.mk.inj (f t)).1
        exact (Prod.mk.inj (f t)).2
      intro d l
      rw [tick,tick,agree _ (by omega),agree _ (by omega),agree _ (by omega)]
  · intro all t _
    let v : Row := fun _ => false
    rw [← changes v,← changes v y]
    exact congrArg (fun w => change w t) (funext fun n => all v n _ (by decide))

/-- Same receiver preparation for both sources. At least one raw
difference appears no later than tick 2p. -/
theorem detects (h : Clock x j p) (g : Clock y k p) (v : Row)
    (e : ¬Indistinguishable x j y k) :
    ∃ t≤2*p, frame (load v x j) t (-1) ≠ frame (load v y k) t (-1) := by
  apply Classical.byContradiction
  intro no
  have f (t : Nat) (l : t≤2*p) :
      record (load v x j) 0 t=record (load v y k) 0 t :=
    Decidable.byContradiction (fun bad => no ⟨t,l,bad⟩)
  apply e
  apply (complete h g).1
  intro t lt
  rw [← changes v,← changes v y,change,change,f _ (by omega),f _ (by omega)]

theorem relocates (h : Clock x j p) (v : Row) :
    Clock (load v x j) 0 p := by
  have a (i : Int) (l : 0≤i) : load v x j i=x (j+i) := by
    simpa only [Ruler.origin] using installed v x j 0 i l
  refine ⟨⟨?_,?_⟩,h.even⟩
  · rw [installed _ _ _ _ _ (by decide),a _ (by decide),Int.add_zero]
    exact h.edge.1
  · intro i l
    rw [installed _ _ _ _ _ (by omega),a _ (by omega)]
    exact h.edge.2 _ (by omega)

end Rule30.Listen
