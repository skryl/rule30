import Rule30.FrontFan

/-!
At the same time the traveling NAND or implication is being
transmitted, the X input repeatedly addresses a second bank.
In the implication layout both raw inputs are also captured by
the retained bank and its initial target is their AND.
-/
namespace Rule30.Rotor.Front.Gate
open Ruler Retain

def entry (m x y : Bool) (k : Nat) := frame (seed m x y) (159+256*k)

theorem ready (m x y : Bool) (k : Nat) : Fresh.Demo.Ready (entry m x y k) := by
  have s : Above (seed m x y) (frame start 9) (-16) :=
    fun _ e => fixed _ _ _ _ (by omega) (by omega) (by omega)
  have q := s.after 159
  rw [← add,show 9+159=168 by rfl] at q
  have h : Fresh.Demo.Ready (frame (seed m x y) 159) :=
    fun t => (q _ (by omega)).trans (Fresh.Demo.ready t)
  rw [entry,add];exact h.later k

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem capture (m x y : Bool) :
    Fresh.Demo.peek (entry m x y 0)=⟨⟨false,!x,!(!m && y)⟩,x && !m && y⟩ := by
  let w := evolve (data m x y) 159
  have e (j : Int) (i : Nat) (eq : j= -4750+i) :
      entry m x y 0 j=w.testBit i := by
    rw [eq];exact (packed_input _ _ _).after 159 _
  have t : Fresh.Demo.peek (entry m x y 0)=
      ⟨⟨w.testBit 4734,w.testBit 4733,w.testBit 4732⟩,w.testBit 4731⟩ := by
    rw [Fresh.Demo.peek,reg,e _ 4734 (by decide),e _ 4733 (by decide),
      e _ 4732 (by decide),e _ 4731 (by decide)]
  rw [t]
  clear t e
  unfold w
  decide +revert +kernel

theorem parity (m x y : Bool) (k : Nat) :
    entry m x y k (-16)=decide (k%2=1) ∧ entry m x y k (-17)=(!x) := by
  induction k with
  | zero =>
    have q := capture m x y
    have a := congrArg (fun z => z.data.addr) q
    have b := congrArg (fun z => z.data.low) q
    simp only [Fresh.Demo.peek,reg] at a b
    exact ⟨a,b⟩
  | succ k ih =>
    have e : entry m x y (k+1)=frame (entry m x y k) 256 := by
      rw [entry,entry,Nat.mul_succ,← Nat.add_assoc,add _ (159+256*k)]
    obtain ⟨a,b,_⟩ := (ready m x y k).control
    rw [e,a,b,ih.1,ih.2]
    exact ⟨Bool.eq_iff_iff.mpr (by simp;omega),rfl⟩

theorem station (m x y : Bool) (k : Nat) :
    let v := entry m x y k
    let a := x ^^ decide (k%2=1)
    Fresh.Demo.Trace (fun t => Fresh.Demo.peek (frame v t)) ∧
    frame v 113 (-17)=a ∧ Fresh.Demo.change v (-18)=(!a) ∧
    Fresh.Demo.change v (-19)=a := by
  have h := ready m x y k
  obtain ⟨_,_,b,c,d⟩ := h.control
  obtain ⟨f,g⟩ := parity m x y k
  rw [g,f,show (!x ^^ !decide (k%2=1))=(x ^^ decide (k%2=1)) by
    cases x <;> cases decide (k%2=1) <;> decide] at b
  rw [b] at c d
  exact ⟨h.trace,b,c,d⟩

/-- Every pair of counts, on the same unedited physical orbit.
The fresh NAND has no dependence on the number of clocked writes
in the bank. Their readout times are given here in ordinary ticks. -/
theorem together (x y : Bool) (k n : Nat) :
    let w := seed true x y
    w (-17)=x ∧ w (-20)=y ∧
    run w (1941+390*n) (-513-96*(n:Int))=(!(x && y)) ∧
    (run w (272+256*k) (253+256*(k:Int)) ^^
      run w (298+256*k) (279+256*(k:Int)))=(x ^^ decide (k%2=1)) := by
  have q := (station true x y k).2.2.2
  rw [Fresh.Demo.change,entry,← add,← add,frame,frame,
      show 159+256*k+113=272+256*k by omega,show 159+256*k+139=298+256*k by omega,
      show -19+↑(272+256*k:Nat)=253+256*(k:Int) by omega,
      show -19+↑(298+256*k:Nat)=279+256*(k:Int) by omega] at q
  exact ⟨(direct true x y).1,(direct true x y).2.1,nand _ _ _,q⟩

end Rule30.Rotor.Front.Gate
