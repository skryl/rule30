import Rule30.DoubleTapeProbeMirrorRays

/-! There is exactly one all-low event per period at every
precision. The recurrence for its date is an acceleration of
the physical test. It can equally be found in chronological order. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
set_option Elab.async false

def test (z : Memory) : Nat → Bool
  | 0 => low z == 0
  | k+1 => test z k && !z.cells (tap z k)

def wait (z : Memory) : Nat → Nat
  | 0 => if pin z then (8-low z)%8 else low z%8
  | k+1 =>
    let t := wait z k
    if (advance z t).cells (tap z k) then t+radix k else t

def high (z : Memory) (k : Nat) := (advance z (wait z k)).cells (tap z k)

variable {z : Memory}

theorem wait.next (z : Memory) (k : Nat) :
    wait z (k+1)=(if high z k then wait z k+radix k else wait z k) := rfl

theorem wait.lt (z : Memory) (k : Nat) : wait z k<radix k := by
  induction k with
  | zero =>
    rw [wait,show radix 0=8 by rfl]
    split <;> omega
  | succ k ih =>
    rw [wait.next,radix.double]
    split <;> omega

theorem Valid.small (h : Valid z) : low z<8 := by
  obtain ⟨d,w⟩ := h.ready
  rw [show low z=d.val from w.measure.1]
  exact d.isLt

private theorem select {t r v : Nat} (c : Bool) (hr : 0<r) (lv : v<r) :
    (t%r=v ∧ (c ^^ decide (t/r%2=1))=false) ↔
    t%(r*2)=(if c then v+r else v) := by
  have m := Nat.mod_lt t hr
  rw [Nat.mod_mul]
  by_cases eq : t/r%2=1
  · rw [eq,Nat.mul_one,decide_eq_true rfl]
    cases c <;> simp <;> omega
  rw [show t/r%2=0 by omega,Nat.mul_zero,decide_eq_false (by decide)]
  cases c <;> simp <;> omega

theorem Valid.clock (h : Valid z) (k t : Nat) :
    test (advance z t) k=true ↔ t%radix k=wait z k := by
  induction k with
  | zero =>
    have l := h.small
    rw [test,beq_iff_eq,h.measure,wait,show radix 0=8 from rfl]
    cases pin z <;> simp <;> omega
  | succ k ih =>
    have e := select (high z k) (t:=t) (by have := radix.min k;omega) (wait.lt z k)
    rw [test,Bool.and_eq_true,Bool.not_eq_true',ih,h.stable,wait.next,radix.double,←e]
    by_cases q : t%radix k=wait z k
    · have r := h.parity (wait z k) k (t/radix k)
      rw [←q,Nat.mod_add_div,q] at r
      rw [r,high]
    simp [q]

theorem Valid.arrive (h : Valid z) (k : Nat) :
    test (advance z (wait z k)) k=true :=
  (h.clock ..).mpr (Nat.mod_eq_of_lt (wait.lt z k))

theorem Valid.first (h : Valid z) (k s : Nat) (lt : s<wait z k) :
    test (advance z s) k=false := by
  have e := h.clock k s
  rw [Nat.mod_eq_of_lt (Nat.lt_trans lt (wait.lt z k))] at e
  cases q : test (advance z s) k
  · rfl
  exact False.elim ((Nat.ne_of_lt lt) (e.mp q))

theorem Valid.immediate (h : Valid z) (k : Nat) :
    test z k=true ↔ wait z k=0 := by
  have a := h.clock k 0
  rw [advance.zero,Nat.zero_mod] at a
  exact a.trans eq_comm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
