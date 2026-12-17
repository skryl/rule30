import Rule30.PentaTollSwiftWakeGate

/-!
A physical register is reused after its write. The delay from that
write to the next gate is fixed for all visits. This is a literal
return on the same moving ray. It holds for both bit values and with
arbitrary lower sites at the writing instant. For separated digit
rays the local gate sees a possibly complemented copy of the bit.
The copy statement compares unedited phases.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
open Ruler Transit.Front
set_option Elab.async false

variable {x : Row} {r : Nat → Int} {i s t : Nat}

theorem Gate.pin (g : Gate x r i t) (h : Rays x 1 r) :
    ∃ j, (j=r (i+1)+1 ∨ j=r (i+1)+2) ∧
      ∀ m, frame x (t+span i*m) j=control x (r (i+1)) (t+span i*m) := by
  let a := r (i+1)+1
  let b := r (i+1)+2
  let f (m : Nat) (j : Int) := frame x (t+span i*m) j
  have pair : ∃ j, (j=a ∨ j=b) ∧
      f 0 j=(f 0 a || f 0 b) ∧ f 1 j=(f 1 a || f 1 b) := by
    have z : (f 0 a || f 0 b)≠(f 1 a || f 1 b) := by
      simpa [f,a,b,Gate,control] using g
    by_cases l : f 0 a || f 1 a
    · refine ⟨a,.inl rfl,?_⟩
      exact (show ∀ p q u v : Bool, (p || q)≠(u || v) → (p || u)=true →
        p=(p || q) ∧ u=(u || v) by decide) _ _ _ _ z l
    refine ⟨b,.inr rfl,?_⟩
    exact (show ∀ p q u v : Bool, ¬(p || u)=true →
      q=(p || q) ∧ v=(u || v) by decide) _ _ _ _ l
  obtain ⟨j,l,c,d⟩ := pair
  have two (k : Int) (e : r (i+1)<k) (m : Nat) : f (m+2) k=f m k := by
    unfold f
    rw [Nat.mul_add,Nat.mul_two,←twice,←Nat.add_assoc]
    exact (h.shift (i+1) _).2 _ e
  refine ⟨j,l,?_⟩
  intro m
  change f m j=(f m a || f m b)
  suffices (f m j=(f m a || f m b)) ∧
      (f (m+1) j=(f (m+1) a || f (m+1) b)) from this.1
  induction m with
  | zero => exact ⟨c,d⟩
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    unfold a b at l
    rw [two _ (by omega),two _ (by unfold a;omega),two _ (by unfold b;omega)]
    exact ih.1

theorem Gate.direct (g : Gate x r i t) (h : Rays x 1 r)
    (adj : r i=r (i+1)+1 ∨ r i=r (i+1)+2) : polarity x r i t=false := by
  have f : frame x (t+span i) (r i)=(!frame x t (r i)) := h.flip _ _
  rw [polarity]
  unfold Gate control at g
  rcases adj with e|e
  · rw [←e,f] at g
    rw [control,←e]
    exact (show ∀ a b c : Bool, (a || b)≠(!a || c) → ((a || b) ^^ a)=false by decide) _ _ _ g
  rw [←e,f] at g
  rw [control,←e]
  exact (show ∀ a b c : Bool, (a || b)≠(c || !b) → ((a || b) ^^ b)=false by decide) _ _ _ g

/-- A family of equal delays from a write to a later one-tick gate. -/
structure Delay (x : Row) (r : Nat → Int) (i s t : Nat) : Prop where
  later : s<t
  bound : t≤s+2*span i
  gate : Gate x r i t
  returns : ∀ m, frame x (t+span i*m) (r i)=frame x (s+span i*m) (r i)

theorem delay (h : Rays x 1 r) (i s : Nat) : ∃ t, Delay x r i s t := by
  obtain ⟨u,l,b,g⟩ := gate h i (s+1)
  have choose : ∃ t, s<t ∧ t≤s+2*span i ∧ Gate x r i t ∧
      frame x t (r i)=frame x s (r i) := by
    by_cases e : frame x u (r i)=frame x s (r i)
    · exact ⟨u,by omega,by omega,g,e⟩
    refine ⟨u+span i,by omega,by omega,g.next h,?_⟩
    have f : frame x (u+span i) (r i)=(!frame x u (r i)) := h.flip _ _
    rw [f]
    exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ e
  obtain ⟨t,a,c,d,e⟩ := choose
  refine ⟨t,a,c,d,?_⟩
  intro m
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact (h.flip i _).trans ((congrArg Bool.not ih).trans (h.flip i _).symm)

/-- At a write time, keep only the strict eastern suffix fixed. The
bit at the writing site is reproduced for either possible value. -/
theorem Delay.storage (d : Delay x r i s t) (m : Nat) {y : Row}
    (e : ∀ j>r i, y j=frame x (s+span i*m) j) :
    frame y (t-s) (r i)=y (r i) := by
  let z := frame x (s+span i*m)
  have v : frame z (t-s) (r i)=z (r i) := by
    have l := d.later
    rw [show z=frame x (s+span i*m) by rfl,←add,
      show s+span i*m+(t-s)=t+span i*m by omega,d.returns]
  by_cases a : y (r i)=z (r i)
  · have u (j : Int) (l : j≥r i) : y j=z j := by
      by_cases b : j=r i
      · rw [b];exact a
      exact e _ (by omega)
    exact (same u _ _ (Int.le_refl _)).trans (v.trans a.symm)
  have w := (front (x:=y) (y:=z) (j:=r i) ⟨a,e⟩ (t-s)).1
  rw [v] at w
  exact (show ∀ a b c : Bool, a≠c → b≠c → a=b by decide) _ _ _ w a

/-- Each recurring output stream supplies every other write to the next
control. All these transfer delays coexist on one unmodified orbit. -/
theorem cascade (h : Rays x 1 r) (i s : Nat) :
    ∃ start : Nat → Nat, start 0=s ∧
      ∀ k, Delay x r (i+k) (start k) (start (k+1)-1) := by
  let start : Nat → Nat := Nat.rec s (fun k u => Classical.choose (delay h (i+k) u)+1)
  refine ⟨start,rfl,?_⟩
  intro k
  change Delay x r (i+k) (start k) (Classical.choose (delay h (i+k) (start k))+1-1)
  rw [Nat.add_sub_cancel]
  exact Classical.choose_spec (delay h (i+k) (start k))

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
