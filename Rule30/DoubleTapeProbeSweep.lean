import Rule30.DoubleTapeProbeDuoPassRun

/-! On the fixed positive orbit the zero test has a contiguous
form. After the low digit, scan west through the first changing
ray at the preceding precision. All cells in that interval must
be blank. The width has a uniform bound independent of elapsed
time. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

def Origin (z : Memory) := ∃ t, z=Mirror.start t

variable {z : Memory} {k w i : Nat}

theorem Origin.valid (a : Origin z) : Valid z := by
  obtain ⟨t,rfl⟩ := a
  exact start.valid _

theorem Origin.pin (a : Origin z) : Mirror.pin z=true := by
  obtain ⟨t,rfl⟩ := a
  exact Pass.start.pin _

theorem Origin.after (a : Origin z) (b : Nat) : Origin (advance z b) := by
  obtain ⟨t,rfl⟩ := a
  exact ⟨t+b,(advance.add ..).symm⟩

theorem right (h : Valid z) (k n : Nat) (j : Int) (l : tap z k<j) :
    (advance z (radix k*n)).cells j=z.cells j := by
  induction n with
  | zero => rw [Nat.mul_zero,advance.zero]
  | succ n ih =>
    rw [Nat.mul_succ,advance.add]
    exact (((h.after _).change k).2 _ (by rw [h.stable];exact l)).trans ih

theorem deep (h : Valid z) (m : k<w) (q : i≤depth z k) : tap z w<ray i := by
  have e := h.rays.earlier m
  unfold tap ray at e ⊢
  omega

theorem selected (e : test z k=true) : low z=0 := by
  induction k with
  | zero => exact beq_iff_eq.mp e
  | succ k ih => exact ih (Bool.and_eq_true _ _ |>.mp e).1

theorem covers (h : Valid z) (e : low z=0)
    (all : ∀ i≤depth z k, z.cells (ray i)=false) : test z (k+1)=true := by
  have r : test z k=true := by
    induction k with
    | zero => rw [test,e];rfl
    | succ k ih =>
      have a := h.rays.lower k
      have d : depth z k≤depth z (k+1) := by unfold tap ray at a;omega
      rw [test,ih (fun i l => all i (Nat.le_trans l d)),tap,all _ d]
      rfl
  rw [test,r,tap,all _ (Nat.le_refl _)]
  rfl

theorem blank (a : Origin z) (k : Nat) :
    test z (k+1)=true ↔ low z=0 ∧ ∀ i≤depth z k, z.cells (ray i)=false := by
  refine ⟨fun e => ⟨selected e,?_⟩,fun r => covers a.valid r.1 r.2⟩
  obtain ⟨t,rfl⟩ := a
  have h := init.valid true
  have g := (h.clock (k+1) t).mp e
  rw [(h.immediate _).mp (init.test ..)] at g
  intro i l
  have p := deep (start.valid t) (Nat.lt_succ_self k) l
  rw [Mirror.start,h.stable] at p
  have u := right h (k+1) (t/radix (k+1)) (ray i) p
  rw [show radix (k+1)*(t/radix (k+1))=t by
    have s := Nat.div_add_mod t (radix (k+1));omega] at u
  exact u.trans (h.edge.2 _ (by change ray i< -6;unfold ray;omega))

theorem depth.bound (a : Origin z) (m : k<w) : depth z k<256*radix w := by
  obtain ⟨t,rfl⟩ := a
  have h := init.valid true
  have l := h.stable t k
  unfold tap ray at l
  have e := (Odometer.first_spec (diff (init true) k) (Mirror.bound (init true) k)).1
  unfold Mirror.bound at e
  dsimp only [advance,init] at e
  have d : radix (k+1)≤radix w :=
    Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) m)
  rw [radix.double] at d
  unfold Mirror.start
  change depth (init true) k≤_ at e
  have := radix.min w
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
