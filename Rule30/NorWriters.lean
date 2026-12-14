import Rule30.NorChannel

/-!
The two writers act on a newly allocated address in every epoch.
The first NOR result controls a nearby reader. The second writer
uses that register again, and another reader sees the updated bit.
This ordinary history is the same at every address. With diagnostic
changes, the command retains the XOR of the changes at that address.
-/
namespace Rule30.NorStream
open Counter Pulse NorSweep Section Writeback

/-- Two phases of the reader. In the ordinary orbit the command is
high in the first phase and low in the second phase. -/
def phase (c : Bool) : Nat := if c then 0 else 4

theorem phase_le (c : Bool) : phase c ≤ 4 := by cases c <;> decide

def word (a b : Choices) (i : Nat) := a i ^^ b i

private theorem triple (a b : Choices) (i k d : Nat) (le : 15+2*k+d ≤ 35)
    {m c e : Bool}
    (table : sample (a i) (b i) k d = m ∧ sample (a i) (b i) k (d+1) = c ∧
      sample (a i) (b i) k (d+2) = e) :
    trace a b (epoch i+k) (site i+d-1) = m ∧
    trace a b (epoch i+k) (site i+d) = c ∧
    trace a b (epoch i+k) (site i+d+1) = e := by
  rw [show site i+d-1=site i-1+d by omega,
    show site i+d+1=site i-1+↑(d+2:Nat) by omega,
    show site i+d=site i-1+↑(d+1:Nat) by omega,
    physical a b i (d:=d) (by omega),physical a b i (d:=d+1) (by omega),
    physical a b i (d:=d+2) (by omega)]
  exact table

private theorem observed (a b : Choices) (i k d : Nat) (le : 15+2*k+d ≤ 35)
    {c e : Bool}
    (table : sample (a i) (b i) k d = true ∧ sample (a i) (b i) k (d+1) = c ∧
      sample (a i) (b i) k (d+2) = e) :
    Gate (trace a b (epoch i+k)) (site i+d) c e := by
  obtain ⟨m,x,y⟩ := triple a b i k d le table
  exact ⟨m,x,y⟩

theorem incoming (a b : Choices) (i : Nat) (c : Bool) :
    Gate (trace a b (epoch i+phase c)) (site i) c false := by
  have table (x y c : Bool) : sample x y (phase c) 0 = true ∧
      sample x y (phase c) (0+1) = c ∧ sample x y (phase c) (0+2) = false := by
    decide +revert +kernel
  simpa only [Int.ofNat_zero,Int.add_zero] using
    observed a b i (phase c) 0 (by have := phase_le c;omega) (table _ _ c)

/-- Every first writer has the same complete NOR interface,
regardless of changes at all earlier addresses. -/
theorem first (a b : Choices) (i : Nat) :
    Gate (trace a b (epoch i+6)) (site i+1) true false ∧
      trace a b (epoch i+7) (site i) = a i := by
  have table (x y : Bool) : sample x y 6 1 = true ∧ sample x y 6 2 = true ∧
      sample x y 6 3 = false := by decide +revert +kernel
  refine ⟨observed a b i 6 1 (by decide) (table _ _),?_⟩
  have tab (x y : Bool) : sample x y 7 1 = x := by decide +revert +kernel
  simpa only [Int.ofNat_one,Int.sub_add_cancel] using
    (physical a b i (k:=7) (d:=1) (by decide)).trans (tab _ _)

/-- One tick after receipt, the written bit is inverted and used
as a command by a different NOR at the same address. -/
theorem first_read (a b : Choices) (i : Nat) :
    Gate (trace a b (epoch i+8)) (site i) (!a i) false ∧
      trace a b (epoch i+9) (site i-1) = a i := by
  have table (x y : Bool) : sample x y 8 0 = true ∧ sample x y 8 1 = !x ∧
      sample x y 8 2 = false := by decide +revert +kernel
  have tab (x y : Bool) : sample x y 9 0 = x := by decide +revert +kernel
  constructor
  · simpa only [Int.ofNat_zero,Int.add_zero] using observed a b i 8 0 (by decide) (table _ _)
  simpa only [Int.ofNat_zero,Int.add_zero] using
    (physical a b i (k:=9) (d:=0) (by decide)).trans (tab _ _)

/-- The second NOR is enabled on the ordinary orbit. The marker
at this gate is sensitive to a change of the first writer. -/
theorem second (a b : Choices) (i : Nat) :
    trace a b (epoch i+9) (site i) = !a i ∧
    trace a b (epoch i+9) (site i+1) = false ∧
    trace a b (epoch i+9) (site i+2) = false := by
  have table (x y : Bool) : sample x y 9 1 = !x ∧ sample x y 9 2 = false ∧
      sample x y 9 3 = false := by decide +revert +kernel
  simpa only [Int.ofNat_one,Int.add_sub_cancel,
    show site i+1+1=site i+2 by omega] using triple a b i 9 1 (by decide) (table _ _)

theorem second_read (a b : Choices) (i : Nat) :
    Gate (trace a b (epoch i+10)) (site i) (!word a b i) false ∧
      trace a b (epoch i+11) (site i-1) = word a b i := by
  have table (x y : Bool) : sample x y 10 0 = true ∧ sample x y 10 1 = !(x ^^ y) ∧
      sample x y 10 2 = false := by decide +revert +kernel
  have g : Gate (trace a b (epoch i+10)) (site i) (!word a b i) false := by
    simpa only [Int.ofNat_zero,Int.add_zero,word] using
      observed a b i 10 0 (by decide) (table _ _)
  refine ⟨g,?_⟩
  rw [local_step _ _ _ 10 (by decide),show test (a i) (b i) (10+1) = false by rfl,
    unchanged,g.result]
  simp [nor]

/-- All gates in this statement occur without interventions.
The reader at tick 10 uses the just-written 1. -/
theorem autonomous (i : Nat) :
    Gate (cell one (epoch i+6)) (site i+1) true false ∧
    cell one (epoch i+7) (site i) = false ∧
    Gate (cell one (epoch i+8)) (site i) true false ∧
    Gate (cell one (epoch i+9)) (site i+1) false false ∧
    cell one (epoch i+10) (site i) = true ∧
    Gate (cell one (epoch i+10)) (site i) true false := by
  simp only [← ordinary]
  obtain ⟨g,y⟩ := first off off i
  obtain ⟨m,c,e⟩ := second off off i
  have h := (second_read off off i).1
  exact ⟨g,y,(first_read off off i).1,
    ⟨by rw [Int.add_sub_cancel];exact m,c,
      by rw [show site i+1+1=site i+2 by omega];exact e⟩,
    h.op,h⟩

end Rule30.NorStream
