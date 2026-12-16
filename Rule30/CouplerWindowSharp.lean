import Rule30.CouplerWindowLimit

/-! Nine ticks is sharp for changing a late first 01 from the
outermost eastern edge of its light cone. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry
namespace Window

def runSeed := lay 0 11 0x25b6
def startWord : Nat := 0x8f44266eaca
def vetoSeed := lay 0 41 (startWord ^^^ 2^9)
def controlSeed := lay 0 11 0x25f6

theorem actual30 : run runSeed 30=lay 0 41 startWord := by
  have e : inspect (fun _ y => y==startWord) 30 11 0x25b6=true := by decide +kernel
  obtain ⟨_,y,h,r⟩ := inspected e 0
  rw [beq_iff_eq.mp h] at r
  exact r

theorem actual39 : First runSeed 0 (30+9) := by
  have e : inspect (fun _ y => y.testBit 0) 39 11 0x25b6=true := by decide +kernel
  obtain ⟨h,y,a,r⟩ := inspected e 0
  refine ⟨⟨h.2.current.trans (by decide),?_⟩,fun i u => (h.1 _ u).2⟩
  change run (lay 0 11 0x25b6) 39 (0+1)=true
  rw [r,top]
  exact a

theorem edit30 (j : Int) :
    vetoSeed j = if j=10 then false else run runSeed 30 j := by
  rw [actual30]
  by_cases e : j=10
  · rw [e,if_pos rfl,vetoSeed,show (10:Int)=0+1+↑(9:Nat) by omega,upper]
    decide
  rw [if_neg e,vetoSeed,lay,lay,Nat.testBit_xor,Nat.testBit_two_pow,
    decide_eq_false (by omega)]
  simp

theorem blocked30 : Off vetoSeed 0 := by
  have e : inspect sleeps 15 41 (startWord ^^^ 2^9)=true := by decide +kernel
  exact silent e 0

theorem sharp9 :
    Lower runSeed 0 11 ∧ First runSeed 0 (30+9) ∧
    SameThrough (run runSeed 30) vetoSeed (0+9) ∧
    run runSeed 30 10=true ∧ vetoSeed 10=false ∧ Off vetoSeed 0 := by
  refine ⟨lower 0 11 _,actual39,?_,?_,?_,blocked30⟩
  · intro i hi
    rw [edit30,if_neg (by omega)]
  · rw [actual30,show (10:Int)=0+1+↑(9:Nat) by omega,upper]
    decide
  rw [edit30,if_pos rfl]


theorem control_bit (j : Int) :
    controlSeed j = if j=7 then true else runSeed j := by
  by_cases h : j=7
  · rw [h,if_pos rfl,controlSeed,show (7:Int)=0+1+↑(6:Nat) by omega,upper]
    decide
  rw [if_neg h,controlSeed,runSeed,lay,lay,
    show 0x25f6=0x25b6 ^^^ 2^6 by decide,Nat.testBit_xor,Nat.testBit_two_pow,
    decide_eq_false (by omega)]
  simp

theorem control :
    runSeed 7=false ∧ run controlSeed 30 10=false ∧ Off controlSeed 0 := by
  have k : inspect sleeps 2 11 0x25f6=true := by decide +kernel
  refine ⟨?_,?_,silent k 0⟩
  · rw [runSeed,show (7:Int)=0+1+↑(6:Nat) by omega,upper]
    decide
  have e : inspect (fun _ z => !z.testBit 9) 30 11 0x25f6=true := by decide +kernel
  obtain ⟨_,z,a,r⟩ := inspected e 0
  rw [controlSeed,r,show (10:Int)=0+1+↑(9:Nat) by omega,upper]
  rw [Bool.not_eq_true'] at a
  exact a

/-- The original run and the edited copy differ at every position
of the fastest westbound path, all the way to the station. -/
theorem descent (i : Nat) (u : i≤9) :
    run vetoSeed i (10-↑i) ≠ run runSeed (30+i) (10-↑i) := by
  intro same
  have left := sharp9.2.2.1.atTime i
  rw [run_add] at same
  have g : SameThrough (run (run runSeed 30) i) (run vetoSeed i) (10-↑i) := by
    intro j h
    by_cases e : j=10-↑i
    · rw [e]
      exact same
    exact left _ (by omega)
  have m := g.atTime (9-i)
  rw [←run_add,←run_add,←run_add,show i+(9-i)=9 by omega] at m
  have f := actual39.1
  apply blocked30 0 9
  rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,hit,m _ (by omega),m _ (by omega)]
  exact f

end Window
end Rule30.Coupler
