import Rule30.QuickStopCadenceLoop

/-! A controlled one-bit register. Each eleven-tick frame has one external edit at tick ten. Between edits every site follows Rule 30. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Memory

/-- A command describes the outcome for each of the two possible inputs.
    The empty option requests a physical alarm. -/
abbrev Command := Option Bool × Option Bool

def select (c : Command) (b : Bool) := if b then c.2 else c.1

/-- Each pin is either left alone, forced low, forced high, or toggled.
    Bit zero of each mask corresponds to site 21. -/
def masks : Command → Nat × Nat
  | (some true, some true) => (10142,644)
  | (some true, some false) => (0,0)
  | (some true, none) => (2,0)
  | (some false, some true) => (15872,16286)
  | (some false, some false) => (3998,3866)
  | (some false, none) => (3484,3354)
  | (none, some true) => (7826,4236)
  | (none, some false) => (24,24)
  | (none, none) => (26,24)

def put (c : Command) (z : Nat) :=
  (z ^^^ (z &&& ((masks c).1 <<< 20))) ^^^ ((masks c).2 <<< 20)

def write (c : Command) (x : Row) : Row :=
  fun i => if 22≤i ∧ i≤34 then (put c (low x)).testBit (i-1).toNat else x i

def result (c : Command) (x : Row) := step (write c (run x 10))

theorem unmodified (x : Row) : result (some true,some false) x=run x 11 := by
  unfold result
  have h (y : Row) : write (some true,some false) y=y := by
    funext i
    rw [write]
    split
    · simp [put,masks,low_bit y (i:=i.toNat-1) (by omega)]
      congr 1
      omega
    rfl
  rw [h]
  rfl

theorem upper (x : Row) (c : Command) : Upper (write c x) 36 (put c (low x)) := by
  intro i l
  rw [write]
  split
  · congr 1
    omega
  have outside : ¬(22≤1+(i:Int) ∧ 1+(i:Int)≤34) := by assumption
  have clean : ∀ j : Fin 36, ¬(21≤j.val ∧ j.val≤33) →
      ((masks c).1 <<< 20).testBit j.val=false ∧
      ((masks c).2 <<< 20).testBit j.val=false := by
    rcases c with ⟨_|⟨_|_⟩,_|⟨_|_⟩⟩ <;> decide +kernel
  obtain ⟨v,w⟩ := clean ⟨i,l⟩ (by dsimp;omega)
  rw [put,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_and,v,w,low_bit x l]
  simp

theorem output (x : Row) (c : Command) (a : Neutral x) :
    Upper (result c x) 35 (Watched.tick true (put c (low (run x 10)))) := by
  have v := (upper (run x 10) c).step
  rw [write_at_zero] at v
  rw [a.primed.clock (by decide),show (0x7c3:Nat).testBit 10=true by decide] at v
  exact v
where
  write_at_zero : write c (run x 10) 0=run x 10 0 := by simp [write]

end Rule30.Quick.Stop.Free.Port.Cadence.Memory
