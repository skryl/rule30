import Rule30.RecurrentPass

/-!
Initialization from only three independently varied cells. The gate
itself does all later writes. The fixed surrounding cells load the
register into all eight possible phases.
-/
namespace Rule30.Recurrent
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

def raw (a b c : Bool) : Nat :=
  0x33da72c8a39e102544bd5b53853a510951756a876879fa3980c33520b1cf16a6 ||| (if a then 1 <<< 8 else 0) |||
    (if b then 1 <<< 6 else 0) ||| (if c then 1 <<< 21 else 0)

def start (a b c : Bool) := seed 256 (raw a b c)

def index (a b c : Bool) : Nat := 4*a.toNat + 2*b.toNat + c.toNat

def phase (a b c : Bool) : Phase := [2,6,4,0,3,7,5,1][index a b c]!

private def loadPlan (a b c : Bool) :=
  parse ["33333331333313333333333333333333333333333333133333313313333333333333333333333333313333333333333331333313313333333333333333333333333333333333333133333333333333333333333333333333133113",
   "33333331333313333333333333333333333333333333133333313313333333333333333333333333331333333313333333333333333333333333333333333333333333333333133333333333333133133333333333313333133133",
   "33333331333313333333333333333333333333333333133333313313333333333333333333333133333333333333333333333313333333313333331333333333333333333333333133333331333333333333333333333333331331",
   "333333313333133333333333333333333333333333331333333133133333333333333333333333333333333333333333333333333333133333333333333333333333333333333333333333333133331331333333333333333331",
   "33333331333313333333333333333333333333333333133333313313333333333313333331133333333333333333333331331333333333333333133333333333333333333333333333333333333333133333333333333333333331",
   "3333333133331333333333333333333333333333333313333331331333331133333331333333333333333331313333333333313333333313331333333333133333333333333331333333333333333333333333333333333333313333",
   "333333313333133333333333333333333333333333331333333133133333333333333333333333333333331333333333333333333133133333333333333333333333333333333333333333333333333333333333133333333313",
   "333333313333133333333333333333333333333333331333333133133333113333333333313333333133333333113333333333333333333333313333333333333333313331133333333333333333333333333333333331133333331133"][index a b c]!

theorem raw_sites (a b c : Bool) :
    start a b c 6 = b ∧ start a b c 8 = a ∧ start a b c 21 = c := by
  decide +revert +kernel

theorem outside (a b c : Bool) (i : Int) (ia : i ≠ 8) (ib : i ≠ 6) (ic : i ≠ 21) :
    start a b c i = start false false false i := by
  unfold start seed
  split
  · rfl
  · split
    · have false_bit (j : Nat) (ne : i ≠ j) (u : Bool) :
          Nat.testBit (if u then 1 <<< j else 0) i.toNat = false := by
        cases u <;> simp [Nat.one_shiftLeft,Nat.testBit_two_pow,show j ≠ i.toNat by omega,
          show i.toNat ≠ j by omega]
      simp only [raw,Nat.testBit_or,false_bit 8 ia,false_bit 6 ib,false_bit 21 ic]
    · rfl

theorem all_phases (s : Phase) : ∃ a b c, phase a b c = s := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem valid (a b c : Bool) :
    prepared 40 256 (raw a b c) (phase a b c) (loadPlan a b c) = true := by
  decide +revert +kernel

theorem enter (a b c : Bool) :
    Ready (frame (start a b c) 40) (phase a b c) :=
  pass (seed_left _ _) (seed_word _ _) (by decide) (valid a b c)

theorem read_later (x : Row) (n k : Nat) :
    inputs x (n+k) = inputs (frame x n) k := by
  rw [read_frame,frame_add,← read_frame]

theorem result (a b c : Bool) (k : Nat) :
    inputs (start a b c) (40+k) = values (advance (phase a b c) k) := by
  rw [read_later,(enter a b c).visible]

theorem run_queue (a b c : Bool) (k : Nat) :
    let x := start a b c
    read (run x (523+13*k)) (-169-6*(k:Int)) = values (advance (phase a b c) k) := by
  have h := result a b c k
  rw [inputs,time,site,show 13*(40+k)+3=523+13*k by omega,
    show 71-6*↑(40+k) = -169-6*(k:Int) by omega] at h
  exact h

end Rule30.Recurrent
