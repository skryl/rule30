import Rule30.LampStopBorrowTripleExit

/-!
Exact meanings of the three outgoing control ports. With all three
enables high they test for 0, 1 and 2 respectively. The middle test
assumes positive width. The end cases for the third test need no
minimum width, because its readout excludes a simultaneous first borrow.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

theorem lower (w : List Bool) (a : last true w=false) :
    number (result true w)+1=number w := by
  have b := debit true w
  simpa [a] using b

theorem positive (w : List Bool) (p : 0<number w) : last true w=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have := ((underflow _ _).mp e).2
  omega

theorem first_test (c : Bool) (w : List Bool) :
    Mode.first.value c false c w=true ↔ c=true ∧ number w=0 :=
  underflow c w

theorem middle_test (w : List Bool) (p : 0<w.length) :
    Mode.second.value true true true w=true ↔ number w=1 := by
  rw [Mode.value,Mode.pick,underflow]
  constructor
  · rintro ⟨_,f⟩
    have a := debit true w
    have m : 2≤2^w.length := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤w.length from p)
    cases e : last true w <;> simp [e] at a <;> omega
  · intro f
    have a := lower w (positive w (by omega))
    exact ⟨rfl,by omega⟩

theorem outer_test (c : Bool) (w : List Bool) :
    Mode.third.value c false c w=true ↔ c=true ∧ number w=1 := by
  rw [Mode.value,Mode.pick,no_borrow,Bool.and_eq_true,Bool.not_eq_true',underflow]
  constructor
  · rintro ⟨⟨rfl,e⟩,a⟩
    have := lower w a
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,h⟩
    have a := positive w (by omega)
    have := lower w a
    exact ⟨⟨rfl,by omega⟩,a⟩

theorem third_test (w : List Bool) :
    Mode.third.value true true true w=true ↔ number w=2 := by
  rw [Mode.value,Mode.pick,Bool.and_eq_true,Bool.not_eq_true',underflow]
  constructor
  · rintro ⟨⟨_,z⟩,a⟩
    have f := lower w a
    have n := debit true (result true w)
    rw [result_length] at n
    have k := bounded w
    cases e : last true (result true w) <;> simp [e] at n <;> omega
  · intro z
    have a := positive w (by omega)
    have f := lower w a
    have d := lower (result true w) (positive _ (by omega))
    exact ⟨⟨rfl,by omega⟩,a⟩

theorem branch (j : Int) (x : Row) (w : List Bool) (v : List Script.Job) :
    let y := install j x true true true .third w (Script.code v)
    let t := 10*w.length+18
    let k := j+16-↑t
    Ready y j 0 true true true w ∧
      Port (run y t) k (decide (number w=2)) (Script.code v) ∧
      run y (t+Script.ticks v) (k-↑(Script.ticks v)+1)=
        Script.value (decide (number w=2)) v := by
  obtain ⟨r,a⟩ := chain j x (g:=true) (h:=true) (r:=true) (fun _ => rfl)
    .third w (Script.code v)
  have z : Mode.third.value true true true w=decide (number w=2) := by
    apply Bool.eq_iff_iff.mpr;simpa using third_test w
  rw [z,Mode.place,Mode.time,Nat.zero_add] at a
  exact ⟨r,a,by rw [run_add];exact Script.final a⟩

end Rule30.LampStop.Borrow.Triple
