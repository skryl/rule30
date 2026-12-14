import Rule30.WatchHeadSplitSignal

/-!
At every reversal a second literal tap can keep either bit, independent
of the control. Over one reversal interval the target is toggled on
exactly one of the two directions. A strip between the taps can depend
on the control. For neighboring taps this strip is empty.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)

variable (e : Train)

def bias (k : Nat) := e.phase (2^k) (e.ray (k+1))
def lane (k : Nat) (q : Bool) := if q then e.phase (2^k) else e.seed

def Wired (k : Nat) (x : Row) :=
  ∀ i>e.ray (k+1), x i=lane e k (x (e.ray k)) i

theorem order (k : Nat) : e.ray (k+1)<e.ray k := by
  have t := e.increasing (show k<k+1 by omega)
  unfold Train.ray
  omega

theorem wire (k : Nat) (q : Bool) :
    e.Armed k (lane e k q) ∧ lane e k q (e.ray k) = q := by
  cases q
  · have t := (e.bounds k).1
    exact ⟨fun _ _ => rfl,e.start.2 _ (by unfold Train.ray;omega)⟩
  have h := e.armed k 1
  have a := e.value k 1
  rw [Nat.mul_one] at h a
  exact ⟨h,a⟩

theorem wire_step (k : Nat) (q : Bool) :
    let x := lane e k q
    let y := frame x (e.spacing k)
    let j := e.ray (k+1)
    (∀ i>j, y i=lane e k (!q) i) ∧
    y j = (x j ^^ q ^^ bias e k) := by
  have t : e.seed (e.ray (k+1))=false :=
    e.start.2 _ (by have := (e.bounds (k+1)).1;unfold Train.ray;omega)
  cases q
  · change (∀ i>e.ray (k+1), e.phase (2^k) i=e.phase (2^k) i) ∧
      bias e k = (e.seed (e.ray (k+1)) ^^ false ^^ bias e k)
    simp [t]
  change (∀ i>e.ray (k+1), frame (e.phase (2^k)) (e.period*2^k) i=e.seed i) ∧
    frame (e.phase (2^k)) (e.period*2^k) (e.ray (k+1))=(bias e k ^^ true ^^ bias e k)
  have a := e.armed (k+1) 1
  have h := e.value (k+1) 1
  rw [←e.phase_add,←Nat.mul_two,←Nat.pow_succ]
  rw [Nat.mul_one] at a h
  exact ⟨a,by rw [h];cases bias e k <;> decide⟩

variable {e} {k : Nat} {x : Row}

theorem Wired.armed (h : Wired e k x) : e.Armed k x := by
  intro i hi
  exact (h i (Int.lt_trans (order e k) hi)).trans ((wire e k _).1 i hi)

/-- Both taps are arbitrary. The formula holds at the next actual
reversal, with every site strictly below the target unrestricted. -/
theorem Wired.step (h : Wired e k x) :
    let y := frame x (e.spacing k)
    let j := e.ray (k+1)
    Wired e k y ∧ y (e.ray k)=(!x (e.ray k)) ∧
    y j = (x j ^^ x (e.ray k) ^^ bias e k) := by
  let q := x (e.ray k)
  let j := e.ray (k+1)
  let u := lane e k q
  have f := wire_step e k q
  have p := h.armed.toggle
  refine ⟨?_,p,?_⟩
  · intro i hi
    rw [p]
    exact (Ruler.same (a:=j+1) (fun a ha => h a (by unfold j at ha;omega))
      _ i (by unfold j;omega)).trans (f.1 i hi)
  by_cases same : x j = u j
  · have ueq : ∀ a≥j, x a=u a := by
      intro a ha
      by_cases eq : a=j
      · rwa [eq]
      exact h a (by unfold j at *;omega)
    change frame x _ j=(x j ^^ q ^^ bias e k)
    rw [Ruler.same ueq _ _ (Int.le_refl _),same]
    exact f.2
  have d : Rightmost x u j := ⟨same,h⟩
  have a := (Ruler.front d (e.spacing k)).1
  have b : frame u (e.spacing k) j=(u j ^^ q ^^ bias e k) := f.2
  rw [b] at a
  exact (show ∀ r s t q b : Bool, r≠s → t≠(s ^^ q ^^ b) → t=(r ^^ q ^^ b) by decide)
    _ _ _ _ _ same a

theorem wired (e : Train) (k n : Nat) (a : low k n=0) : Wired e k (e.install n) := by
  have f (m : Nat) : Wired e k (e.phase (2^k*m)) := by
    induction m with
    | zero =>
      have t := (e.bounds k).1
      rw [Nat.mul_zero,e.zero,Wired,e.start.2 _ (by unfold Train.ray;omega)]
      exact fun _ _ => rfl
    | succ m ih =>
      rw [Nat.mul_succ,e.phase_add]
      exact ih.step.1
  rw [Train.install,at_zero k n a]
  exact f _

theorem adjacent (h : e.Armed k x) (touch : e.ray (k+1)=e.ray k-1) :
    Wired e k x := by
  intro i hi
  rw [touch] at hi
  by_cases eq : i=e.ray k
  · rw [eq]
    exact (wire e k _).2.symm
  exact (h _ (by omega)).trans ((wire e k _).1 _ (by omega)).symm

theorem Wired.always (h : Wired e k x) (m : Nat) :
    Wired e k (frame x (e.spacing k*m)) := by
  induction m with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h
  | succ m ih => rw [Nat.mul_succ,Ruler.add];exact ih.step.1

theorem Wired.double (h : Wired e k x) :
    let y := frame x (e.spacing k*2)
    y (e.ray (k+1))=(!x (e.ray (k+1))) ∧
    ∀ i>e.ray (k+1), y i=x i := by
  have a := h.step
  have b := a.1.step
  dsimp only
  rw [Nat.mul_two,Ruler.add]
  constructor
  · rw [b.2.2,a.2.2,a.2.1]
    exact (show ∀ r q z : Bool, (r ^^ q ^^ z ^^ !q ^^ z) = !r by decide) _ _ _
  intro i hi
  have c := b.1 i hi
  rw [b.2.1,a.2.1,Bool.not_not] at c
  exact c.trans (h i hi).symm

end Rule30.HeadSplit
