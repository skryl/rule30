import Rule30.TwinWord

/-!
A second-pass replacement of the two comparison contacts reruns the
whole fold with the supplied operands. Every unselected ray at the
second tick is left intact.
-/
namespace Rule30.Twin
open RingScan

def invertBits (u : Tape) : Tape := fun i => !u i

def alternate (h e s m d : Tape) (n : Nat) (v : Bool) :=
  atTime (edit₂ (masks h e m d) n (atTime (boot h e s n v) (date₂ n))) (date₃ n-date₂ n)

variable (h e s m d : Tape) (v : Bool) {n k i : Nat}

theorem masked_step (k : Nat) :
    result (gates s k) (masks h e m d k) v=(((v ^^ !m k) && d k) ^^ s k) := by
  unfold result main effective masks gates Op.diff
  cases m k <;> cases d k <;> cases s k <;> cases v <;> rfl

theorem masked_carry (k : Nat) :
    carry (gates s) (masks h e m d) v k=runBit (invertBits m) (invertBits d) s v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [carry,ih,masked_step,runBit]
    simp [invertBits]

theorem transfer (a : i<width n) :
    alternate h e s m d n v i=read₃ (gates s) (masks h e m d) n v i := by
  let t := masks h e m d
  let x := edit₂ t n (atTime (boot h e s n v) (date₂ n))
  have q := (wait x (width n+1) (width n+2) 2 i (by omega) (by omega) (by omega)).2
  refine q.trans ?_
  rw [sample₃ _ _ _ a]
  apply same_prefix _ i a
  intro j b
  have l : atTime (boot h e s n v) (date₂ n) j=scan (one (gates s) t n v) j :=
    (prepared₂ (gates s) h e v b).trans (sample₂ _ _ _ b)
  unfold x two
  simp only [edit₂,l,t]

theorem changes (a : k<n) :
    let x := alternate h e s m d n v
    let w := runBit (invertBits m) (invertBits d) s v
    x (index k+7)=(w k ^^ !m k) ∧ x (index k+41)=w (k+1) := by
  dsimp only
  rw [transfer _ _ _ _ _ _ (site a (by decide)),thirdB _ _ _ a,masked_carry,
    transfer _ _ _ _ _ _ (site a (by decide)),(physical _ _ _ a).output,masked_carry,masked_step,
    runBit]
  constructor
  · change (m k ^^ !_)=_
    cases m k <;> cases runBit (invertBits m) (invertBits d) s v k <;> rfl
  simp [invertBits]

theorem untouched (x : Tape) (t : Masks) (n i : Nat)
    (off : ∀ k<n,i≠index k+7 ∧ i≠index k+26) : edit₂ t n x i=x i := by
  by_cases a : i<7 ∨ width n≤i
  · exact if_pos a
  obtain ⟨k,r,l,u,rfl⟩ := inside a
  have := off _ l
  rw [edit_second _ _ l u,later,if_neg (by omega),if_neg (by omega)]

end Rule30.Twin
