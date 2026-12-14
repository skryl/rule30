import Rule30.ForwardBalanceLoad

/-!
One repeating, program-dependent update on three literal records.
The third record is changed by the freshly written first bit AND
the complement of the stored second bit. That intermediate result
drives the following physical cell. All three final values return.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through rays actual)

def Operation (z : Row) (x : Tape) (s : Place) (k : Nat) :=
  let t := s.period*k
  let e := read (rays z (t+s.early x)) s.d
  let u := read (rays z (t+s.load x)) s.d
  let v := read (rays z (t+s.write x)) s.d
  let w := read (rays z (t+s.test x)) s.d
  let d := read (rays z (t+s.finish x)) s.d
  let n := read (rays z (t+s.period+s.load x)) s.d
  rays z t s.tap=true ∧ u.b=(e.a ^^ e.b ^^ s.bias x) ∧
  v=u.write ∧ w=v.gate ∧
  rays z (t+s.test x+1) (s.d+4)=(rays z (t+s.test x) (s.d+4) ^^ (w.c || w.b)) ∧
  d=u.balance (s.carry x) ∧ n=d

variable {x z : Tape} {s u : Place}

theorem Circuit.physical (h : Circuit x s) (a : Through z x s.d) (k : Nat) :
    Operation (row z) x s k := by
  have e := h.retain a k
  have p := h.operation e
  unfold Operation
  simp only [actual]
  have t := output (steps z (s.period*k+s.test x)) s.d
  rw [←show steps z (s.period*k+s.test x+1)=push (steps z (s.period*k+s.test x)) by rfl] at t
  refine ⟨(h.arm.copy e).command,?_,?_,?_,t,?_,?_⟩
  · rw [steps_add,steps_add]
    exact h.compute e
  · rw [steps_add,steps_add]
    exact p.1
  · rw [steps_add,steps_add]
    exact p.2.1
  · rw [steps_add,steps_add]
    exact p.2.2
  · rw [steps_add z (s.period*k+s.period),steps_add,steps_add]
    exact h.reloaded e

theorem Circuit.kind (h : Circuit x s) (b : Candidate x u)
    (p : u.period=s.period+s.period) :
    s.d+2≤u.d ∧ (s.carry x=true ↔ u.d=s.d+2) := by
  have m := b.invert
  have n := b.returns
  rw [p] at m n
  have bad : ∀ a : Bool,a≠(!a) := by decide
  have e : s.d+2≤u.d := by
    by_cases a : u.d+1≤s.d+2
    · exact False.elim (bad _ ((h.spare _ a).symm.trans m))
    omega
  refine ⟨e,?_⟩
  constructor
  · intro a
    by_cases j : s.d+3≤u.d
    · have f := h.two_trips
      rw [a,Bool.xor_true] at f
      exact False.elim (bad _ ((n _ j).symm.trans f))
    omega
  intro a
  rw [show u.d+1=s.d+3 by omega,h.two_trips] at m
  exact (show ∀ a b : Bool,(a ^^ b)=(!a) → b=true by decide) _ _ m

/-- Each program uses a finite initial patch and blank exteriors. The
caller may choose any three bits per installed station. -/
theorem machine (y : Bool) (p : Nat → Triple) (n : Nat) :
    let c := compile y p n
    ForwardWall.Edge c.x c.f ∧
    (∀ i, i<n →
      let b := compile y p i
      let s := b.slot
      ∀ k, Operation (row c.x) b.x s k ∧
        read (rays (row c.x) (s.period*k+s.load b.x)) s.d=
          (p i).advance (s.carry b.x) k) ∧
    (∀ i, c.f+12802+i≤(c.place i).d ∧
      ∀ k, Operation (row c.x) c.x (c.place i) k) := by
  have h := compiled y p n
  refine ⟨h.edge,?_,?_⟩
  · intro i e
    dsimp only
    intro k
    obtain ⟨a,b⟩ := bank y p e
    refine ⟨a.physical b.earlier k,?_⟩
    rw [actual,steps_add]
    exact b.future a k
  intro i
  obtain ⟨a,b,_⟩ := h.place i
  exact ⟨b,fun k => a.physical (fun _ _ => rfl) k⟩

/-- On a single 38-cell program, infinitely many such operations use
the freshly written command at ray 8. -/
theorem growing (y : Bool) (i k : Nat) :
    let x := ForwardCarry.seed y
    let s := station y i
    i+12839≤s.d ∧ s.tap=8 ∧
    ForwardCarry.Commit (row x) y (s.period*(k+1)) ∧
    Operation (row x) x s (k+1) := by
  obtain ⟨h,b⟩ := levels y i
  refine ⟨b,?_,?_,h.physical (fun _ _ => rfl) _⟩
  · unfold station choose
    split <;> rfl
  dsimp only
  unfold station choose
  split
  · exact ForwardCarry.commit y i k
  · exact ForwardCarry.commit y (i+1) k

end Rule30.ForwardBalance
