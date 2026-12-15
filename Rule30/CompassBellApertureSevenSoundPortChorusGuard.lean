import Rule30.CompassBellApertureSevenSoundPortChorusPulse

/-!
The observer never reads the trigger. Six sites strictly west of
it at the start of a candidate window, followed by the local
oscillator trace, suffice to certify a high input on any row.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Packet (Has)
def Guard (x : Row) (q : Int) :=
  x (q-11)=false ∧ x (q-8)=false ∧ x (q-7)=true ∧
  x (q-4)=true ∧ x (q-3)=true ∧ x (q-1)=false
def Report (x : Row) (q : Int) := Guard x q ∧ Breaks x q

private def check : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,t,z =>
    (localRule (Canal.ground t 1) (Canal.clock t) (z.testBit 0)==
      (if n=0 then false else Canal.clock (t+1))) &&
      check n (t+1) (Watched.tick (Canal.clock t) z)

private def strip (a b c d e f : Bool) (i : Nat) :=
  [a,false,b,c,false,true,d,e,true,true,f,false][i]?.getD false

private theorem table : ∀a b c d e f : Bool,
    check 13 12 (Plan.Packed.pack (strip a b c d e f) 12)=false := by decide +kernel

variable {x : Row} {q : Int} {n t z : Nat}

private theorem tail (h : Has x (q-12) (n+1) z) (f : x (q-13)=Canal.clock t) :
    Has (step x) (q-12) n (Watched.tick (Canal.clock t) z) := by
  intro i l
  cases i with
  | zero =>
    rw [Watched.tick_zero,h 0 (by omega),h 1 (by omega),←f,step]
    congr 1 <;> congr 1 <;> omega
  | succ j =>
    rw [Watched.tick_next,h j (by omega),h (j+1) (by omega),h (j+2) (by omega),step]
    congr 1 <;> congr 1 <;> omega

private theorem follows (h : Has x (q-12) n z)
    (f : ∀i<n,panel (run x i) q=beat (t+i))
    (g : run x n (q-13)=false) : check n t z=true := by
  induction n generalizing t x z with
  | zero => rfl
  | succ n ih =>
    have v := f 0 (by omega)
    have p : x (q-14)=Canal.ground t 1 := congrArg (fun y=>y.2.2.1) v
    have d : x (q-13)=Canal.clock t := by
      have a : x (q-13)=Canal.ground t 0 := congrArg (fun y=>y.2.2.2) v
      exact a.trans (Canal.lower 0 t 0 0 |>.symm.trans (Canal.lower 0 t 0).current)
    have u : ∀i<n,panel (run (step x) i) q=beat (t+1+i) := by
      intro i l
      rw [show step x=run x 1 from rfl,←run_add,Nat.add_assoc]
      exact f _ (by omega)
    have e : run (step x) n (q-13)=false := by
      rw [show step x=run x 1 from rfl,←run_add,Nat.add_comm]
      exact g
    rw [check,ih (tail h d) u e,Bool.and_true,beq_iff_eq,←p,←d,h 0 (by omega)]
    rw [Int.natCast_zero,Int.add_zero]
    have b : step x (q-13)=localRule (x (q-14)) (x (q-13)) (x (q-12)) := by
      rw [step,show q-13-1=q-14 by omega,show q-13+1=q-12 by omega]
    rw [←b]
    split
    · subst n;exact e
    have w := u 0 (by omega)
    have a : step x (q-13)=Canal.ground (t+1) 0 := congrArg (fun y=>y.2.2.2) w
    exact a.trans (Canal.lower 0 (t+1) 0 0 |>.symm.trans (Canal.lower 0 (t+1) 0).current)

theorem necessary (h : Report x q) : x q=true := by
  cases e : x q
  · let a := x (q-12)
    let b := x (q-10)
    let c := x (q-9)
    let d := x (q-6)
    let f := x (q-5)
    let j := x (q-2)
    have v : Has x (q-12) 13 (Plan.Packed.pack (strip a b c d f j) 12) := by
      obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆⟩ := h.1
      intro i l
      rw [Plan.Packed.pack_bit]
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
      rcases this with h|h|h|h|h|h|h|h|h|h|h|h|h
      all_goals subst i
      · rw [show q-12+↑(0:Nat)=q-12 by omega]
        rfl
      · rw [show q-12+↑(1:Nat)=q-11 by omega,d₁]
        rfl
      · rw [show q-12+↑(2:Nat)=q-10 by omega]
        rfl
      · rw [show q-12+↑(3:Nat)=q-9 by omega]
        rfl
      · rw [show q-12+↑(4:Nat)=q-8 by omega,d₂]
        rfl
      · rw [show q-12+↑(5:Nat)=q-7 by omega,d₃]
        rfl
      · rw [show q-12+↑(6:Nat)=q-6 by omega]
        rfl
      · rw [show q-12+↑(7:Nat)=q-5 by omega]
        rfl
      · rw [show q-12+↑(8:Nat)=q-4 by omega,d₄]
        rfl
      · rw [show q-12+↑(9:Nat)=q-3 by omega,d₅]
        rfl
      · rw [show q-12+↑(10:Nat)=q-2 by omega]
        rfl
      · rw [show q-12+↑(11:Nat)=q-1 by omega,d₆]
        rfl
      · rw [show q-12+↑(12:Nat)=q by omega,e]
        rfl
    have w := follows v h.2.1 (congrArg (fun y=>y.2.2.2) h.2.2)
    exact False.elim (Bool.false_ne_true ((table a b c d f j).symm.trans w))
  rfl

theorem guarded (h : West x q) : Guard x q := by
  rw [Guard,show q-11=q-29+↑(18:Nat) by omega,←h 18 (by omega),
    show q-8=q-29+↑(21:Nat) by omega,←h 21 (by omega),
    show q-7=q-29+↑(22:Nat) by omega,←h 22 (by omega),
    show q-4=q-29+↑(25:Nat) by omega,←h 25 (by omega),
    show q-3=q-29+↑(26:Nat) by omega,←h 26 (by omega),
    show q-1=q-29+↑(28:Nat) by omega,←h 28 (by omega)]
  decide

theorem report (h : West x q) : Report x q ↔ x q=true := by
  rw [Report,and_iff_right (guarded h),gate h]

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
