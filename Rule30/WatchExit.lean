import Rule30.WatchRanks

/-!
One tested bit drives a permanent decision. After two lows, a run of
ones resets the low twelve bits for *all* possible remaining data.
The final three-high instruction places this suffix in the invariant.
-/
namespace Rule30.Watched.Control

theorem high_add (m n x : Nat) : high (m+n) x=high n (high m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,high]
  | succ m ih => rw [Nat.succ_add,high,ih];rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private theorem first_pair (x : Nat) : high 9 x%4=2 := by
  have a : ∀ j : Fin 2048, high 9 j.val%4=2 := by decide +kernel
  rw [(high_match 9 (initial x (2+9))).clip]
  exact a ⟨x%2048,by omega⟩

private theorem retained {x : Nat} (a : x%4=2) :
    tick true x%4=2 ∧ tick true x >>> 2 = tick true (x >>> 2) := by
  constructor
  · rw [((initial x (2+1)).tick true).clip]
    rcases (show x%2^(2+1)=2 ∨ x%2^(2+1)=6 by omega) with h|h <;> rw [h] <;> decide
  have b : x.testBit 1=true := Match.same (n:=2) a 1 (by decide)
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero => rw [Nat.testBit_shiftRight,tick_zero,tick_next,b];rfl
  | succ j =>
    rw [Nat.testBit_shiftRight,show 2+(j+1)=2+j+1 by omega,tick_next,tick_next (x >>> 2)]
    simp only [Nat.testBit_shiftRight,Nat.add_assoc]

private theorem keeps {x : Nat} (a : x%4=2) (k : Nat) :
    high k x%4=2 ∧ high k x >>> 2 = high k (x >>> 2) := by
  induction k generalizing x with
  | zero => exact ⟨a,rfl⟩
  | succ k ih =>
    have h := retained a
    rw [high,high,←h.2]
    exact ih h.1

theorem alternating (x n i : Nat) (h : i<2*n) :
    (high (9*n) x).testBit i=decide (i%2=1) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [show 9*(n+1)=9+9*n by omega,high_add]
    obtain ⟨a,b⟩ := keeps (first_pair x) (9*n)
    match i with
    | 0 => exact Match.same (n:=2) a 0 (by decide)
    | 1 => exact Match.same (n:=2) a 1 (by decide)
    | j+2 =>
      rw [Nat.add_comm j 2,←Nat.testBit_shiftRight,b,ih _ _ (by omega),
        show (2+j)%2=j%2 by omega]

theorem clean (x : Nat) : high 54 x%4096=2730 := by
  have r : ∀ i : Fin 12, (2730:Nat).testBit i.val=decide (i.val%2=1) := by decide
  have m : Match (high 54 x) 2730 12 := by
    intro i hi
    exact (alternating x 6 i hi).trans (r ⟨i,hi⟩).symm
  exact m.clip

theorem safe_exit (x : Nat) : Gap (launch [3] (high 54 x)) 4
    (launch [] (act 3 (high 54 x))) ∧ Stable (act 3 (high 54 x)) := by
  let y := high 54 x
  have c : y%4096=2730 := clean _
  have z : y.testBit 0=false := Match.same (n:=12) c 0 (by decide)
  refine ⟨jump _ _ z,?_⟩
  have t : ∀ j : Fin 32, act 3 (2730+4096*j.val)%2^13∈A := by decide +kernel
  have h := t ⟨(y/4096)%32,by omega⟩
  change act 3 (2730+4096*((y/4096)%32))%2^13∈A at h
  rw [show 2730+4096*((y/4096)%32)=y%2^(13+3+1) by omega,
    ← (act_match 3 (initial y (13+3+1))).clip] at h
  exact h

def probe : List Nat := [0,54,3]

def input (cs : List Nat) (w : Nat) := launch cs (w <<< 1)

theorem operand (cs : List Nat) (w i : Nat) : input cs w (2+↑i)=w.testBit i := by
  rw [input,launch,show (2:Int)+↑i=1+↑(i+1:Nat) by omega,right]
  simp [Nat.testBit_shiftLeft]

theorem take {w : Nat} (h : w.testBit 0=true) : First (input probe w) 1 := by
  apply (jump probe (w <<< 1) (by simp [Nat.testBit_shiftLeft])).report
  rw [gate]
  change (tick false (w <<< 1)).testBit 0=true
  rw [tick_zero,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft];simp only [h];rfl

theorem skip {w : Nat} (h : w.testBit 0=false) :
    ¬ alarm.eventually (input probe w) := by
  rw [input,(jump probe (w <<< 1) (by simp [Nat.testBit_shiftLeft])).eventual]
  have z : (act (focus probe) (w <<< 1)).testBit 0=false := by
    change (tick false (w <<< 1)).testBit 0=false
    rw [tick_zero,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft];simp only [h];rfl
  rw [(jump (rest probe) _ z).eventual]
  obtain ⟨p,q⟩ := safe_exit (tick false (act (focus probe) (w <<< 1)))
  change ¬ alarm.eventually (launch [3] (high 54 _))
  rw [p.eventual]
  exact q.silent

end Rule30.Watched.Control
