import Rule30.ReturnRoute

/-!
The programmed region is finite. Every path uses the same period-816
left background and constant-zero right background. The data bit
changes only a single physical site.
-/
namespace Rule30.ReturnMemory
open Motion

def extent (k m : Nat) := 3184+2022*m+1439*k

private theorem incoming_tail (m : Nat) : Tailed (arriving destination m) (296+2022*m) := by
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    have e := (ih.code_of back).place_of hop
    rw [show 296+2022*(m+1)=296+2022*m+144*14+6 by omega]
    exact e

theorem background (k m : Nat) : Tailed (route destination k m) (extent k m) := by
  induction k with
  | zero =>
    have e := (((incoming_tail m).code_of back).place_of join).code_of turn
    rw [show extent 0 m=296+2022*m+144*14+8+144*6 by unfold extent;omega]
    exact e
  | succ k ih =>
    let a := extent k m-1
    rw [show extent k m=a+1 by unfold a extent;omega] at ih
    rw [show extent (k+1) m=a+144*10 by unfold a extent;omega]
    exact ih.omit_of.code_of forward

def row (k m : Nat) (b : Bool) : Row := fun i =>
  let j := beginAt k m
  if i≤j then route destination k m (j-i).toNat
  else if i≤j+13 then RightMemory.payload b (i-j) else false

theorem prepared (k m : Nat) (b : Bool) :
    Travel (row k m b) (beginAt k m) b destination k m := by
  constructor
  · intro i
    rw [row,if_pos (by omega : beginAt k m-↑i≤beginAt k m)]
    congr 1
    omega
  apply start
  intro i lo hi
  rw [row,if_neg (by omega : ¬beginAt k m+i≤beginAt k m),
    if_pos (by omega : beginAt k m+i≤beginAt k m+13),show beginAt k m+i-beginAt k m=i by omega]

theorem independent (k m : Nat) (i : Int) (hi : i≠beginAt k m+3) :
    row k m true i=row k m false i := by
  simp only [row]
  split
  · rfl
  split
  · have e := RightMemory.one_cell (i-beginAt k m) (by omega)
    rw [RightMemory.seed,RightMemory.seed,if_neg (by omega : ¬i-beginAt k m≤0),
      if_neg (by omega : ¬i-beginAt k m≤0)] at e
    exact e
  rfl

theorem input (k m : Nat) (b : Bool) :
    row k m b (beginAt k m+3)=(!b) := by
  simp only [row,if_neg (by omega : ¬beginAt k m+3≤beginAt k m),
    if_pos (by omega : beginAt k m+3≤beginAt k m+13),show beginAt k m+3-beginAt k m=3 by omega]
  exact RightMemory.bit _

def encoding (plan : List Bool → Nat × Nat) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w :=
    let (k,m) := plan w.tail
    beginAt k m-↑(extent k m)+1
  data w :=
    let (k,m) := plan w.tail
    List.ofFn fun i : Fin (extent k m+13) =>
      row k m (w.head?.getD false) (beginAt k m-↑(extent k m)+1+i.val)

theorem physical (plan : List Bool → Nat × Nat) (w : List Bool) :
    (encoding plan).row w=row (plan w.tail).1 (plan w.tail).2 (w.head?.getD false) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · rename_i h
    rw [Latched.left_at,←background (plan w.tail).1 (plan w.tail).2]
    simp only [row,if_pos (by omega : i≤beginAt (plan w.tail).1 (plan w.tail).2)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  simp only [Period.read,row,if_neg (by omega : ¬i≤beginAt (plan w.tail).1 (plan w.tail).2),
    if_neg (by omega : ¬i≤beginAt (plan w.tail).1 (plan w.tail).2+13)]
  simp

def round (n : Nat) := (12*n+14,2*n+1)

def trips := encoding (fun w => round w.length)

theorem travels (w : List Bool) :
    Travel (trips.row w) 0 (w.head?.getD false) destination (12*w.tail.length+14)
      (2*w.tail.length+1) := by
  rw [trips,physical]
  have u := prepared (12*w.tail.length+14) (2*w.tail.length+1) (w.head?.getD false)
  rw [show beginAt (12*w.tail.length+14) (2*w.tail.length+1)=0 by unfold beginAt;omega] at u
  exact u

theorem round_trip (w : List Bool) (t : Nat) :
    Latched.alarm.fires (run (trips.row w) (148*w.tail.length+174+t)) ↔
      t%17=2 ∧ w.head?.getD false=true := by
  rw [run_add]
  exact ((travels w).round_trip.run t).report

end Rule30.ReturnMemory
