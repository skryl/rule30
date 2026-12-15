import Rule30.ForwardLoomBendWheelInstall

/-! The extra eastward flight and the admission fit entirely
outside the backwards cone of the observer. Full-column comparisons
retain their three exceptional offsets on the longer period. -/
namespace Rule30.ForwardLoom.Bend.Wheel
open HiddenTile
open HiddenTile.Willow (Slot)
open HiddenTile.Twig (Feed Map state)
open HiddenTile.Ivy (probe differs)

variable {x y z : Row} {i j : Slot} {m : Map} {n p t : Nat} {f : Feed}

theorem Turn.compare (g : Turn x i m z) (h : Turn y j m z) (l : t<period) :
    run x t probe≠run y t probe ↔ differs i j t := by
  by_cases e : t<Ivy.period
  · exact g.home.round.diff h.home.round e
  unfold Ivy.period at e
  have w : run x t probe=run y t probe := by
    rw [show t=Ivy.period+(t-Ivy.period) by unfold Ivy.period;omega,run_add,run_add y]
    apply light_cone
    intro a _ b
    have s : a<0 := by unfold period at l;unfold probe Ivy.period at b;omega
    exact (g.home.output.base _ s).trans (h.home.output.base _ s).symm
  exact iff_of_false (fun v => v w) (by unfold differs;omega)

theorem Ready.compare (g : Ready x f n i) (h : Ready y f n j) (k : Nat) (l : t<period) :
    run x (period*k+t) 0≠run y (period*k+t) 0 ↔ differs (state f n i k) (state f n j k) t := by
  rw [run_add,run_add y,←Ivy.trace,←Ivy.trace]
  exact (g.after k).turn.compare (h.after k).turn l

theorem Ready.periodic (g : Ready x f 0 i) (r : Ivy.Repeats f 0 p)
    (same : ∀k,state f 0 i (k+p)=state f 0 i k) :
    Ivy.Cyclic (run x) 0 (period*p) := by
  intro t _
  let k := t/period
  let a := t%period
  have l : a<period := Nat.mod_lt _ (by decide)
  have h := (g.after (k+p)).turn
  have v := (g.after k).turn
  have w : Ivy.Repeats f (k+1) p := ⟨r.1,fun _ _ => r.2 _ (Nat.zero_le _)⟩
  rw [Nat.zero_add,r.2 _ (Nat.zero_le _),show k+p+1=k+1+p by omega,common w,same] at h
  rw [Nat.zero_add] at v
  have e := h.compare v l
  rw [Ivy.trace,Ivy.trace,atTurn,atTurn,←run_add,←run_add,
    show period*k+a=t by exact Nat.div_add_mod _ _,
    show period*(k+p)+a=t+period*p by
      rw [Nat.mul_add];have : period*k+a=t := Nat.div_add_mod _ _;omega] at e
  exact Classical.byContradiction (fun z => (by simpa [differs] using e.mp z))

end Rule30.ForwardLoom.Bend.Wheel
