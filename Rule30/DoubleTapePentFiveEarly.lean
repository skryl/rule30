import Rule30.DoubleTapePentFiveRun

/-! Eight fixed readings detect the preceding seam when paired with the
current symbol. No assumption is made on either loading interval. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable {q : State} {s : Nat → State} {f : Nat → Bool} {t : Nat}

def lock (f : Nat → Bool) (u : Nat) :=
  f u=true ∧ f (u-101)=false ∧ f (u-202)=false ∧ f (u-303)=false ∧
  f (u-404)=false ∧ f (u-429)=false ∧ f (u-438)=false ∧ f (u-466)=false

private theorem phase (j : Fin 429) :
    plain (5640+j.val)=false → plain (5631+j.val)=false → plain (5603+j.val)=false →
      j.val=0 ∨ j.val=101 ∨ j.val=202 ∨ j.val=303 ∨ j.val=404 :=
  by decide +revert +kernel

theorem View.lock (h : View f s) (i : Nat) : FiveRead.lock f (6566*i+6069) := by
  have a := geometry (s i)
  have c : f (6566*i+6069)=true := by
    have e := h.edge i
    rw [show plain 6069=false by decide +kernel] at e
    cases a' : f (6566*i+6069) <;> simp_all
  refine ⟨c,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [Nat.add_sub_assoc (by decide),h.late _ _ (by omega) (by omega)] <;> decide +kernel

theorem View.locked (h : View f s) (i d : Nat) (l : d<429)
    (a : FiveRead.lock f (6566*i+6069+d)) : d=0 := by
  obtain ⟨_,a,b,c,e,g,k,m⟩ := a
  have z := geometry (s i)
  rw [show 6566*i+6069+d-429=6566*i+(5640+d) by omega,h.late _ _ (by omega) (by omega)] at g
  rw [show 6566*i+6069+d-438=6566*i+(5631+d) by omega,h.late _ _ (by omega) (by omega)] at k
  rw [show 6566*i+6069+d-466=6566*i+(5603+d) by omega,h.late _ _ (by omega) (by omega)] at m
  have p := (h.lock i).1
  rcases phase ⟨d,l⟩ g k m with v|v|v|v|v
  · exact v
  · change d=101 at v
    rw [v,Nat.add_sub_cancel,p] at a; contradiction
  · change d=202 at v
    rw [v,Nat.add_sub_cancel,p] at b; contradiction
  · change d=303 at v
    rw [v,Nat.add_sub_cancel,p] at c; contradiction
  change d=404 at v
  rw [v,Nat.add_sub_cancel,p] at e; contradiction

def ready (q : State) (f : Nat → Bool) (t : Nat) :=
  2160≤t ∧ symbol q f t ∧ lock f (t-1694)

theorem View.aligned (h : View f s) (i : Nat) (b : t<6566)
    (a : ready q f (6566*i+t)) : 0<i ∧ t=1197 := by
  have l := a.1
  have w : f (6566*i+t-1694-101)≠f (6566*i+t-1694) := by
    rw [a.2.2.2.1,a.2.2.1];decide
  by_cases e : t<1197
  · apply False.elim;apply w
    rw [show 6566*i+t-1694-101=6566*(i-1)+(4771+t) by omega,
        show 6566*i+t-1694=6566*(i-1)+(4771+t)+101 by omega]
    exact h.steady (i-1) (by omega) (by omega)
  by_cases r : 5563≤t
  · apply False.elim;apply w
    rw [show 6566*i+t-1694-101=6566*i+(t-1795) by omega,
        show 6566*i+t-1694=6566*i+(t-1795)+101 by omega]
    exact h.steady i (by omega) (by omega)
  by_cases m : 1626≤t
  · have n : tap q≤404 := by unfold tap;omega
    have eq := h.steady i (t:=t+tap q) (by omega) (by omega)
    rw [←Nat.add_assoc,a.2.1.1,a.2.1.2.1] at eq
    cases eq
  have z := a.2.2
  rw [show 6566*i+t-1694=6566*(i-1)+6069+(t-1197) by omega] at z
  have d := h.locked (i-1) (t-1197) (by omega) z
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
