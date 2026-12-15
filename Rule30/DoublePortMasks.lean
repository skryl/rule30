import Rule30.DoublePortMaskRead

/-!
Scope of the mask construction. Hold the carrier fixed, with its
physical A and B readouts. Every injective representation of the
remaining parity that respects the transition agrees with our
calibration up to one global complement. Exactly eight phases
allow a change of B parity by one cell while preserving C parity.
-/
namespace Rule30.Double.Mask

abbrev Recoding := Fin 16 → Bool → Bool → Bool

/-- The raw port parity assigned to (A, B mod 2, C mod 2). -/
def calibration (m : Table) : Recoding :=
  fun a p q => q ^^ bias m a ^^ (twist m && p)

structure Compatible (m : Table) (e : Recoding) : Prop where
  distinguish : ∀ a p, e a p false≠e a p true
  advance : ∀ a p q,
    e (State.down a) (p ^^ decide (a≠0)) (q ^^ (p ^^ m a))=
      (e a p q ^^ (p ^^ base a))

theorem compatible (m : Table) : Compatible m (calibration m) where
  distinguish a p := by simp [calibration]
  advance a p q := by
    exact (show ∀ b f g r u t v w : Bool, (f ^^ g ^^ (t && b))=(v ^^ w) →
      (u ^^ (r ^^ w) ^^ g ^^ (t && (r ^^ b)))=
        ((u ^^ f ^^ (t && r)) ^^ (r ^^ v)) by decide +kernel)
      _ _ _ p q _ _ _ (correction m a)

private abbrev Phase := Fin 16 × Bool

private def forward (v : Phase) : Phase :=
  (State.down v.1, v.2 ^^ decide (v.1≠0))

/-- First reach phase zero. Another sixteen steps reverse the B bit. -/
private theorem reset (v : Phase) :
    let n := v.1.val + if v.2 ^^ v.1.val.testBit 0 then 16 else 0
    iterateSource forward v n=(0,false) := by
  obtain ⟨a,p⟩ := v
  exact (show ∀ (a : Fin 16) (p : Bool),
    iterateSource forward (a,p) (a.val+if p ^^ a.val.testBit 0 then 16 else 0)=
      (0,false) by decide +kernel) a p

private def difference (m : Table) (e : Recoding) (v : Phase) :=
  e v.1 v.2 false ^^ calibration m v.1 v.2 false

private theorem independent {m : Table} {e : Recoding} (h : Compatible m e)
    (a : Fin 16) (p q : Bool) :
    (e a p q ^^ calibration m a p q)=difference m e (a,p) := by
  exact (show ∀ f g : Bool → Bool, f false≠f true → g false≠g true →
    ∀ b, (f b ^^ g b)=(f false ^^ g false) by
      intro f g r t b
      cases b with
      | false => rfl
      | true =>
        exact (show ∀ x y z w : Bool, x≠y → z≠w → (y ^^ w)=(x ^^ z) by decide)
          _ _ _ _ r t)
    (e a p) (calibration m a p) (h.distinguish a p) ((compatible m).distinguish a p) q

private theorem invariant {m : Table} {e : Recoding} (h : Compatible m e)
    (v : Phase) (n : Nat) :
    difference m e (iterateSource forward v n)=difference m e v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [iterateSource,ih]
    obtain ⟨a,p⟩ := v
    rw [forward,← independent h _ _ (false ^^ (p ^^ m a)),
      h.advance,(compatible m).advance]
    exact (show ∀ x y z : Bool, ((x ^^ z) ^^ (y ^^ z))=(x ^^ y) by decide) _ _ _

/-- There is no freedom to vary the polarity independently by phase
once the mask and the physical A and B carrier are fixed. -/
theorem rigidity {m : Table} {e : Recoding} (h : Compatible m e) :
    ∃ k : Bool, ∀ a p q, e a p q=(calibration m a p q ^^ k) := by
  refine ⟨difference m e (0,false),?_⟩
  intro a p q
  let v : Phase := (a,p)
  let n := v.1.val + if v.2 ^^ v.1.val.testBit 0 then 16 else 0
  have w := invariant h v n
  rw [show iterateSource forward v n=(0,false) from reset v] at w
  have r := (independent h a p q).trans w.symm
  exact (show ∀ x y z : Bool, (x ^^ y)=z → x=(y ^^ z) by decide) _ _ _ r

/-- Reversing B with C fixed requires XOR 2 or XOR 3. The choice is
independent of the actual cell values and of the global complement. -/
theorem change {m : Table} {e : Recoding} (h : Compatible m e)
    (a : Fin 16) (p q : Bool) :
    (Port.mk a (!p) (e a (!p) q)).code =
      (Port.mk a p (e a p q)).code ^^^ (if direct m a then 2 else 3) := by
  obtain ⟨k,r⟩ := rigidity h
  have w : e a (!p) q=(e a p q ^^ twist m) := by
    rw [r,r]
    exact (show ∀ x t b c : Bool,
      (x ^^ (t && !b) ^^ c)=(x ^^ (t && b) ^^ c ^^ t) by decide)
      (q ^^ bias m a) (twist m) p k
  rw [w]
  exact (show ∀ (a : Fin 16) (p z t : Bool),
      (Port.mk a (!p) (z ^^ t)).code =
        (Port.mk a p z).code ^^^ (if Port.direct a ^^ t then 2 else 3)
    by decide +kernel) _ _ _ (twist m)

theorem eight (m : Table) : (List.finRange 16).countP (direct m)=8 := by
  unfold direct
  cases twist m <;> decide +kernel

/-- Keeping all zero labels with a state map that leaves A and B
unchanged would force the two tables to agree. -/
theorem preserve_zero {m r : Table} (f : State → State)
    (a : ∀ s, (f s).a=s.a) (b : ∀ s, (f s).b=s.b)
    (zero : ∀ s, (f s).c=0 ↔ s.c=0)
    (commute : ∀ s, f (step m s)=step r (f s)) : m=r := by
  funext i
  let s : State := ⟨i,0,0⟩
  have c : (f s).c=0 := (zero s).mpr rfl
  have h := zero (step m s)
  rw [commute] at h
  simp only [step,c,State.p,b,a] at h
  change (0-((false ^^ r i).toNat:Int)=0 ↔ 0-((false ^^ m i).toNat:Int)=0) at h
  cases l : m i <;> cases t : r i <;> simp [l,t] at h ⊢

end Rule30.Double.Mask
