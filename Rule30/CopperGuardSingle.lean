import Rule30.CopperGuardWord

/-!
A ray entering from the left at either of the last two readings
destroys the six-bit signature. This supports a one-site trial
at either distance parity without a second reference cell.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard

theorem decisive {a b : Nat → Bool} {f d : Nat} (base : Prefix b f)
    (same : ∀ i<f+4, a i=b i) (g : Single a)
    (lo : f+4≤d) (hi : d≤f+5) : a d=b d := by
  obtain ⟨t,z,h⟩ := g
  have e : t=f := by
    by_cases w : t<f
    · have u := same t (by omega)
      rw [base.1 _ w,h.1] at u;contradiction
    by_cases v : f<t
    · have u := same f (by omega)
      rw [z _ v,base.2.1] at u;contradiction
    omega
  subst t
  rcases (show d=f+4 ∨ d=f+5 by omega) with rfl|rfl
  · rw [h.2.2.2.1,base.2.2.2.2.1]
  rw [h.2.2.2.2,base.2.2.2.2.2,same _ (by omega)]

theorem intact {a b : Nat → Bool} {f : Nat} (base : Prefix b f)
    (same : ∀ i≤f+5, a i=b i) : Prefix a f := by
  refine ⟨fun i h => (same _ (by omega)).trans (base.1 _ h),?_⟩
  unfold Six
  rw [same _ (by omega),same _ (by omega),same _ (by omega),
    same _ (by omega),same _ (by omega),same _ (by omega)]
  exact base.2

/-- A positive reading needs the next cell to the west to be clear
when the left tap is low. Everything else outside the gap is free. -/
theorem singleCrossing {x : Row} {s r : Int} (h : x s=true)
    (z : ∀ i, r<i → i<s → x i=false)
    (a : x r=false → x (r-1)=false) (f : Nat)
    (l : r+2*↑f+4≤s) (u : s≤r+2*↑f+5) :
    (Single (fun i => run x i (s-↑f)) ↔ x r=false) ∧
    (x r=false → Prefix (fun i => run x i (s-↑f)) f) := by
  let y : Row := fun i => if i<s then false else x i
  have p : ∀ i<s, y i=false := fun _ g => if_pos g
  have k : y s=true := by simp [y,h]
  have front := frontWord p k f
  have same (i : Int) (v : r<i) : x i=y i := by
    by_cases b : i<s
    · rw [z _ v b,p _ b]
    exact (if_neg b).symm
  have yes (e : x r=false) : Prefix (fun i => run x i (s-↑f)) f := by
    refine intact front ?_
    intro i b
    apply light_cone
    intro j q _
    by_cases d : j=r-1
    · rw [d,a e,p _ (by omega)]
    by_cases c : j=r
    · rw [c,e,p _ (by omega)]
    exact same j (by omega)
  refine ⟨⟨?_,fun e => ⟨f,yes e⟩⟩,yes⟩
  intro g
  apply Classical.byContradiction
  intro b
  have m : Rightmost x y r := ⟨by rw [p _ (by omega)];exact b,same⟩
  let d := (s-↑f-r).toNat
  have v := (m.after d).1
  rw [show r+↑d=s-↑f by unfold d;omega] at v
  apply v
  refine decisive front ?_ g (by unfold d;omega) (by unfold d;omega)
  intro i e
  exact light_cone (fun j q _ => same j (by omega))

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
