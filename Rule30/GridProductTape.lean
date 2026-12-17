import Rule30.GridProductLocal

/-!
Apply the three-tick gate to the very same literal tape that supplies
the Peres register. The first controls are the actual Peres output
and its neighbors. Each subsequent operation uses the just-written
result and three more independently placed tape digits.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Wire.Head (differs)

def view (m : Nat) (p : Data) (w : Digits) (t : Nat) :=
  run (install m p w) (beginTime m+t)

/-- At the beginning of each operation the new positions 0, -1,
and -2 are reached by the next three tape digits. -/
theorem enters (m : Nat) (p : Data) {w v : Digits} {t k : Nat}
    (h : differs w v (t+k)) :
    Rightmost (view m p w t) (view m p v t) (-↑k) := by
  have d := (Wire.Beat.difference (Wire.Stream.tail m p h)).after (beginTime m+t)
  rw [show -↑(beginTime m+(t+k))+↑(beginTime m+t:Nat)=(-↑k:Int) by omega] at d
  exact d

theorem opens (m : Nat) (p : Data) (w : Digits) :
    let y := view m p w 0
    y 1=(p.d ^^ (p.b && p.c)) ∧ y 2=(p.b ^^ p.c) ∧ y 3=p.b ∧ y 4=true := by
  have g := (Wire.Peres.crossing (Wire.Peres.literal m p w).1).2.2.2
  exact ⟨congrArg Wire.Register.Four.c g,congrArg Wire.Register.Four.b g,
    congrArg Wire.Register.Four.a g,congrArg Wire.Register.Four.marker g⟩

theorem write (m : Nat) (p : Data) (w : Digits) (t : Nat) :
    let x := view m p w t
    view m p w (t+3) 1=gate (x 2) (x 3 || x 4) (x 1) (x 0) (x (-1)) (x (-2)) := by
  unfold view
  rw [←Nat.add_assoc,run_add _ (beginTime m+t) 3]
  exact third _

theorem next_result (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    let x := view m p w (3*j)
    let y := view m p w (3*(j+1))
    y 1=gate (x 2) (x 3 || x 4) (x 1) (x 0) (x (-1)) (x (-2)) ∧
      run (change x) 3 1=(y 1 ^^ active x) := by
  rw [Nat.mul_succ]
  refine ⟨write _ _ _ _,?_⟩
  dsimp only
  rw [switches]
  unfold view
  rw [←Nat.add_assoc,run_add _ (beginTime m+3*j) 3]

/-- The data-dependent address is decided by previously processed
cells. The selected digit is either the next or the second next one.
A change there reverses the dependence on the generated result.
No restrictions on the rest of the incoming data are needed. -/
theorem controls (m : Nat) (p : Data) {w v : Digits} {t : Nat}
    (h : differs w v (t+offset (view m p w t))) :
    let x := view m p w t
    let y := view m p v t
    (∀ i≥1,x i=y i) ∧ offset x=offset y ∧ active y= !active x ∧
      (run (change x) 3 1 ^^ run x 3 1 ^^ run (change y) 3 1 ^^ run y 3 1)=true := by
  have d := enters m p h
  obtain ⟨a,b⟩ := selector d
  refine ⟨fun i l => d.2 _ (by omega),b.symm,a,?_⟩
  dsimp only
  rw [switches,switches,a]
  exact (show ∀ z w b : Bool,(z ^^ b ^^ z ^^ (w ^^ !b) ^^ w)=true by decide) _ _ _

/-- A single change on the installation, as distinct from an edit
to a generated cell in a diagnostic test. -/
theorem paired (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    let x := view m p w (3*j)
    let v := Wire.Head.flip w (3*j+offset x)
    let y := view m p v (3*j)
    (∀ i≥1,x i=y i) ∧ offset x=offset y ∧ active y= !active x ∧
      (run (change x) 3 1 ^^ run x 3 1 ^^ run (change y) 3 1 ^^ run y 3 1)=true :=
  controls m p (Wire.Head.flipped _ _)

theorem target (m : Nat) (p : Data) {w v : Digits} {t : Nat}
    (h : differs w v (t+2)) :
    let x := view m p w t
    let y := view m p v t
    (∀ i≥ -1,x i=y i) ∧ active x=active y ∧ view m p w (t+3) 1≠view m p v (t+3) 1 := by
  have d : Rightmost (view m p w t) (view m p v t) (-2) := enters m p h
  refine ⟨fun i l => d.2 _ (by omega),?_,?_⟩
  · dsimp only
    rw [active,active,d.2 _ (by decide),d.2 _ (by decide),d.2 _ (by decide),
      d.2 _ (by decide),d.2 _ (by decide)]
  exact (Wire.Stream.every m p h).2.1

end Rule30.Grid.Product
