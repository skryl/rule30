import Rule30.TrackRideLaunch

/-! Both the Y1 contact at the opening of a cycle and the X1 contact
five ticks later have a lasting effect. Removing either one produces
a low register at the next return. Every later on-register diagnostic
read differs between the two futures. -/
namespace Rule30.TrackRide
open TrackBrake (iterate)
open RightMemory (Ready col)
open TrackGraft (flip)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def wide (r : Nat) := 0x6cf ||| (opening r <<< 12)

variable {x : Row} {j : Int}

theorem extended (h : Ready x j true) :
    ∃r : Fin 128, Field x (j-15) 0 36 (wide r.val) := by
  obtain ⟨r,a⟩ := register h
  refine ⟨r,?_⟩
  intro i _ v
  rw [wide,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases b : i<12
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,
      show j-15+↑i-↑(0:Nat)=j-↑(15-i:Nat) by omega,h.1]
    exact (show ∀n : Fin 12,col (15-n.val) 0=(0x6cf:Nat).testBit n.val by decide +kernel)
      ⟨i,b⟩
  rw [decide_eq_true (by omega),Bool.true_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show 0x6cf<2^12 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]
  exact a.at_site _ _ (by omega) (by omega) (by omega)

def altered (x : Row) (j : Int) (atX : Bool) :=
  if atX then run (flip (run x 5) (j+5)) 5 else run (flip x (j+6)) 10

def erased (u : Nat) (atX : Bool) :=
  if atX then iterate (iterate u 5 ^^^ (1 <<< 25)) 5 else iterate (u ^^^ (1 <<< 21)) 10

private theorem table : ∀r : Fin 128,∀q : Bool,
    let u := erased (wide r.val) q
    (∀n : Fin 6,u.testBit (26-n.val)=col n.val 0) ∧
    (∀i : Fin 4,u.testBit (27+i.val)=((if q then 5 else 3):Nat).testBit i.val) := by
  decide +kernel

theorem damaged (h : Ready x j true) (q : Bool) : Ready (altered x j q) (j+1) false := by
  obtain ⟨r,a⟩ := extended h
  have e : Field (altered x j q) (j-15) 10 36 (erased (wide r.val) q) := by
    cases q
    · exact (a.edit 21 (j+6) (by omega)).advance 10
    exact ((a.advance 5).edit 25 (j+5) (by omega)).advance 5
  apply RightMemory.ready.mpr
  constructor
  · intro n
    by_cases b : n<6
    · rw [e.at_site (26-n) _ (by omega) (by omega) (by omega)]
      exact (table r q).1 ⟨n,b⟩
    rw [←h.next.1]
    cases q
    · exact TrackGraft.left_of_edit _ _ _ _ (by omega)
    rw [show 10=5+5 by decide,run_add]
    exact TrackGraft.left_of_edit _ _ _ _ (by omega)
  have u : Center.Reverse.word (altered x j q) (j+1+1) 4=if q then 5 else 3 := by
    apply word_of _ _ _ (by cases q <;> decide)
    intro i
    rw [e.at_site (27+i.val) _ (by omega) (by omega) (by omega)]
    exact (table r q).2 i
  simp only [RightMemory.Window,Bool.false_eq_true,if_false,u]
  cases q <;> decide

theorem persistent (h : Ready x j true) (n : Nat) (q : Bool) (m : Nat) :
    let y := run x (10*n)
    let z := j+↑n
    run (run y 10) (10*m+2) (z+1+↑m+1)=true ∧
    run (altered y z q) (10*m+2) (z+1+↑m+1)=false := by
  have e := h.travel n
  exact ⟨e.next.sample m,(damaged e q).sample m⟩

end Rule30.TrackRide
