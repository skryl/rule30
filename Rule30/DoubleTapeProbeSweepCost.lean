import Rule30.DoubleTapeProbeSweepControl

/-! The largest sweep uses W = 2C, independent of elapsed time and
of the current values. Counting all physical visits including
travel gives a cubic per-instruction bound in C and degree seven
in the input magnitudes plus the instruction count for the run. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

def budget (c : Nat) := 9*c+(2*c)*((2*c)*(256*(2*c)+262))

theorem budget.mono {a b : Nat} (h : a≤b) : budget a≤budget b :=
  Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))

theorem duration.cost {Q : Type} {s : Store} (a : Origin s.mem) (pc : Q) (i : Two.Instr Q) :
    2*capacity s≤duration pc s i ∧ duration pc s i≤budget (capacity s) := by
  rw [duration,issue.correct a]
  have g := Pass.delay.cost s i
  dsimp only
  refine ⟨Nat.le_trans g.1 (Nat.le_add_right ..),Nat.add_le_add g.2 ?_⟩
  rw [overhead,block,far,radix.double,Nat.mul_comm (radix (size s)) 2]
  exact Nat.le_refl _

def limit (b : Nat) := (2*b+8)*(2*b+1)

theorem limit.mono {a b : Nat} (h : a≤b) : limit a≤limit b :=
  Nat.mul_le_mul (by omega) (by omega)

theorem rate {Q : Type} (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    date p c n<date p c (n+1) ∧
    date p c (n+1)≤date p c n+budget (limit (c.x+c.y+n)) := by
  let u := execute p c n
  have g := invariant p c n
  have a : Origin u.data.mem := ⟨_,g.2⟩
  have t := duration.cost a u.pc (p u.pc)
  have b : 8≤capacity u.data := radix.min _
  have h : 0<duration u.pc u.data (p u.pc) := by omega
  exact ⟨Nat.lt_add_of_pos_right h,Nat.add_le_add_left
    (Nat.le_trans t.2 (budget.mono g.1.limit.capacity)) _⟩

theorem extent {Q : Type} (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    date p c n≤(n+1)*budget (limit (c.x+c.y+n)) := by
  induction n with
  | zero =>
    have e := Within.ready c
    have h : Pass.beginAt c<capacity (encode c).data :=
      fits _ e.spec.2.small e.spec.2.short
    have q : Pass.beginAt c<limit (c.x+c.y) := Nat.lt_of_lt_of_le h e.limit.capacity
    simp only [date,Nat.add_zero,Nat.one_mul,budget]
    omega
  | succ n ih =>
    have t := budget.mono (limit.mono (show c.x+c.y+n≤c.x+c.y+(n+1) by omega))
    rw [Nat.succ_mul]
    exact Nat.le_trans (rate p c n).2 (Nat.add_le_add
      (Nat.le_trans ih (Nat.mul_le_mul_left _ t)) t)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
