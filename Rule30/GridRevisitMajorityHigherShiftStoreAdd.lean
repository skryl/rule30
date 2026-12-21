import Rule30.GridRevisitMajorityHigherShiftStorePass

/-!
A single stationary site receives two programmed values and the
computed answer in that order. Those three raw values form a
binary register which increments forever, starting at the last
arrival. Its first carry into the answer needs exactly four ticks.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit.Wake
open Carrier (ray)
open Arithmetic (Tape)
open LampStop.Borrow.Script (Job)
set_option maxHeartbeats 1400000
set_option Elab.async false

def cell (y : Row) (t q : Nat) (j : Int) :=
  run y (t+4*q) (j-214124-↑(4*q:Nat))

def Binary (y : Row) (t : Nat) := ∀q : Nat,
  cell y t (q+1) 30=(!cell y t q 30) ∧
  cell y t (q+1) 118=(cell y t q 118 ^^ cell y t q 30) ∧
  cell y t (q+1) 214124=(cell y t q 214124 ^^ (cell y t q 30 && cell y t q 118))

variable {x : Row} {n m : Nat} {v : Tape} {b : Bool}

theorem due (n m : Nat) : date n 2 m=slide n 2 m+214124 := by
  rw [date,Chart.addresses.2.2];rfl

theorem status (x : Row) (n m q : Nat) (j : Int) :
    cell (row x n 2 m) (date n 2 m) q j=ray (ray x (date n 2 m)) (4*q) j := by
  rw [cell,←Chart.addresses.2.2,locate]

theorem Serving.binary (h : Serving x n 2 m v b) : Binary (row x n 2 m) (date n 2 m) := by
  intro q
  have g : 4∣date n 2 m+1+7 := by rw [due];unfold slide;omega
  have a := Chart.forever h.receive g q
  simp only [status,Nat.mul_succ,Carrier.add _ (4*q) 4]
  exact ⟨a.low,a.middle,a.high⟩

theorem Serving.carry (h : Serving x n 2 m v b) :
    run (row x n 2 m) (date n 2 m+4) (-4)=(b ^^ (v 0 && v 1)) := by
  have d : 4∣date n 2 m+1+7 := by rw [due];unfold slide;omega
  have q := (Chart.forever h.receive d 0).high
  rw [Nat.mul_zero,Transit.Wake.start,←Chart.addresses.2.2,←Chart.addresses.2.1,
    ←Chart.addresses.1,h.receive.value,(h.receive.word 0 (by decide)).1,
    (h.receive.word 1 (by decide)).1] at q
  have e := locate x n 2 m 4 (site 2)
  rw [Int.sub_self,show (0:Int)-↑(4:Nat)= -4 by decide] at e
  exact e.trans q

theorem Offers.binary {F : Device} {t : Nat} (h : Offers F t b) (r : Nat)
    (w : List Bool) (q : List Job) (m : Nat) (v : Tape) :
    let n := release t r w q
    let L := slide n 2 m
    let y := board F t r w q 2 m v
    let d := answer b w q
    run y (L+30) 0=v 0 ∧ run y (L+118) 0=v 1 ∧ run y (L+214124) 0=d ∧
      run y (L+214128) (-4)=(d ^^ (v 0 && v 1)) ∧ Binary y (L+214124) := by
  have g := h.serve r w q 2 m v
  have p := g.passes
  have a := g.carry
  have e := g.binary
  rw [due] at a e
  exact ⟨p.1,p.2.1,p.2.2,a,e⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
