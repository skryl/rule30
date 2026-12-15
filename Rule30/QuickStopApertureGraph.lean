import Rule30.QuickStopFreeTen

/-! Width refinement for finite intervals of ordinary Rule 30 evolution.
All arithmetic tables are checked by kernel reduction. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

structure Graph where
  width : Nat
  size : Nat
  data : Nat

def Graph.word (g : Graph) (i : Nat) := (g.data >>> (64*i)) % 2^33
def Graph.phase (g : Graph) (i : Nat) := (g.data >>> (64*i+33)) % 16
def Graph.road (g : Graph) (i : Nat) (h : Bool) :=
  (g.data >>> (64*i+37+13*h.toNat)) % 8192
def Graph.tip (g : Graph) (i : Nat) := (g.word i).testBit (g.width-1)

structure Lift where
  depth : Nat
  data : Nat

def Lift.code (p : Lift) (i : Nat) (h : Bool) := (p.data >>> (28*i+14*h.toNat))%16384

/-- For an interval with fixed width, a starting rank can only increase
and an ending rank can only decrease. Away from both ends, only vertex
indices remain. Both right neighbours are checked on every edge. -/
abbrev Good (g h : Graph) (p : Lift) (i : Nat) (u : Bool) :=
  let a := p.code i u
  let j := g.road i u
  a<h.size+2*p.depth ∧
  (a<h.size → h.phase a=g.phase i ∧ h.word a=entry g.width (g.word i) u) ∧
  (j<g.size → ∀ v : Bool,
    let b := p.code j (g.tip i ^^ (u || v))
    (h.size≤b → b<h.size+p.depth → h.size≤a ∧ a<b) ∧
    (h.size+p.depth≤a → h.size+p.depth≤b ∧ b<a) ∧
    (a<h.size → b<h.size → h.road a v=b))

def impB (a b : Bool) := !a || b

def valid (g h : Graph) (p : Lift) (i : Nat) (u : Bool) : Bool :=
  let a := p.code i u
  let j := g.road i u
  let check := fun v =>
    let b := p.code j (g.tip i ^^ (u || v))
    impB (decide (h.size≤b)) (impB (decide (b<h.size+p.depth))
      (decide (h.size≤a) && decide (a<b))) &&
    impB (decide (h.size+p.depth≤a)) (decide (h.size+p.depth≤b) && decide (b<a)) &&
    impB (decide (a<h.size)) (impB (decide (b<h.size)) (h.road a v == b))
  decide (a<h.size+2*p.depth) &&
    impB (decide (a<h.size)) ((h.phase a == g.phase i) && (h.word a == entry g.width (g.word i) u)) &&
    impB (decide (j<g.size)) (check false && check true)

def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && scan f n

def checked (g h : Graph) (p : Lift) :=
  scan (fun i =>
    scan (fun k =>
      let j := 64*i+k
      impB (decide (j<g.size)) (valid g h p j false && valid g h p j true)) 64)
    ((g.size+63)/64)

abbrev Checks (g h : Graph) (p : Lift) := h.width=g.width+1 ∧ checked g h p=true

variable {g h : Graph} {p : Lift}

theorem impB_iff (a b : Bool) : impB a b=true ↔ (a=true → b=true) := by
  cases a <;> cases b <;> decide

theorem scan_read {f : Nat → Bool} {i n : Nat} (h : scan f n=true) (l : i<n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    by_cases e : i=n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

theorem works (c : Checks g h p) {i : Nat} (l : i<g.size) (u : Bool) : Good g h p i u := by
  have d := c.2
  unfold checked at d
  have k := scan_read d (i:=i/64) (by omega)
  have e := scan_read k (i:=i%64) (by omega)
  dsimp only at e
  rw [show 64*(i/64)+i%64=i by omega,impB_iff,decide_eq_true_eq] at e
  have a : valid g h p i u=true := by
    cases u
    · exact (Bool.and_eq_true_iff.mp (e l)).1
    · exact (Bool.and_eq_true_iff.mp (e l)).2
  simp only [valid,Bool.and_eq_true,impB_iff,decide_eq_true_eq,beq_iff_eq] at a
  refine ⟨a.1.1,a.1.2,?_⟩
  intro t v
  cases v
  · exact ⟨(a.2 t).1.1.1,(a.2 t).1.1.2,(a.2 t).1.2⟩
  exact ⟨(a.2 t).2.1.1,(a.2 t).2.1.2,(a.2 t).2.2⟩

end Rule30.Quick.Stop.Free.Port.Aperture
