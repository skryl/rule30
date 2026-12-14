import Rule30.SensorLate

/-!
Two independent input cells at sites 5656 and 5696. All branches stay
quiet through tick 23504. The next readings include a half adder, the
complemented carry, a NOR, and the individual inputs again.
-/
namespace Rule30.Sensor.Plan.Adder

open ReturnMemory

def data (a b : Bool) : Nat := if b then Late.key a ||| (1 <<< 5691) else Late.key a

def stream (a b : Bool) : Nat := if b then
  if a then 0x710000000000000000 else 0x968000000000000000
  else Late.stream a

def seedRow (a b : Bool) := row false (data a b)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 40000000 in
private theorem yes : verify false (packed (data true true)) (stream true true) 72=true := by
  decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 40000000 in
private theorem no : verify false (packed (data false true)) (stream false true) 72=true := by
  decide +kernel

theorem checked (a b : Bool) :
    verify false (packed (data a b)) (stream a b) 72=true := by
  cases b with
  | false => exact Late.checked a
  | true => cases a;exact no;exact yes

private theorem exposed (a b : Bool) (j : Nat) :
    seedRow a b (1+↑j)=(packed (data a b)).testBit j :=
  loaded false _ _ Nat.lt_log2_self j

theorem second (a b : Bool) (i : Int) :
    seedRow a b i=if i=5696 then b else Late.seedRow a i := by
  by_cases h : i≤0
  · rw [if_neg (by omega),seedRow,Late.seedRow,row,row,seed,seed,if_pos h,if_pos h]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [exposed,Late.exposed]
  by_cases e : j=5695
  · subst j;cases a <;> cases b <;> decide +kernel
  rw [if_neg (by omega)]
  cases b with
  | false => rfl
  | true =>
    simp only [data,if_true,packed,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : j-4<5691
    · simp [show ¬5691≤j-4 by omega]
    have u : (1:Nat).testBit (j-4-5691)=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1<2^1 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [u]

theorem apart (a b : Bool) (i : Int) :
    seedRow a b i=if i=5656 then a else if i=5696 then b else seedRow false false i := by
  rw [second,second]
  by_cases p : i=5656
  · subst i;simp [Late.site]
  rw [if_neg p]
  by_cases q : i=5696
  · rw [if_pos q,if_pos q]
  have z : Late.seedRow false i=Late.seedRow true i := by
    exact Classical.byContradiction (fun u => p ((Late.isolated i).mp u))
  rw [if_neg q,if_neg q,if_neg q]
  cases a
  · rfl
  exact z.symm

def signal (a b : Bool) : Nat → Bool
  | 63 => a ^^ b
  | 64 => a && b
  | 65 => !(a && b)
  | 66 => !a
  | 67 => !(a || b)
  | 68 => b
  | 69 => a
  | 70 => a
  | 71 => !a
  | _ => false

private theorem table : ∀ a b : Bool, ∀ n : Fin 72,
    (stream a b).testBit n.val=signal a b n.val := by decide +kernel

theorem samples (a b : Bool) (n : Nat) (hn : n<72) :
    reading (seedRow a b) n=signal a b n :=
  ((Plan.samples _ _ _ _).mp (checked a b) n hn).trans (table a b ⟨n,hn⟩)

theorem reports (a b : Bool) (t : Nat) (ht : t<26856) :
    (alarm false).fires (run (seedRow a b) t) ↔ ∃ n, t=373*n+6 ∧ signal a b n=true := by
  rw [seedRow,Plan.reports (checked a b) _ (by omega)]
  exact exists_congr fun n => and_congr_right fun h =>
    by rw [show (stream a b).testBit n=signal a b n from table a b ⟨n,by omega⟩]

theorem quiet (a b : Bool) (t : Nat) (ht : t<23505) :
    ¬ (alarm false).fires (run (seedRow a b) t) := by
  rw [reports _ _ _ (by omega)]
  rintro ⟨n,h,u⟩
  have e : ∀ x y : Bool, ∀ k : Fin 63, signal x y k.val=false := by decide
  have z : signal a b n=false := e a b ⟨n,by omega⟩
  rw [u] at z;contradiction

theorem read (a b : Bool) (n : Nat) (hn : n<72) :
    let x := seedRow a b
    run x (373*n+6) 1=signal a b n ∧ run x (373*n+46) (-24)=signal a b n := by
  have h : Ready (seedRow a b) false false := prepared _ _
  rw [←samples _ _ _ hn]
  exact ⟨(h.loop n).1,(h.loop n).2.2.1⟩

theorem adder (a b : Bool) :
    let x := seedRow a b
    run x 23505 1=(a ^^ b) ∧ run x 23878 1=(a && b) ∧
    run x 24251 1=(!(a && b)) ∧ run x 25370 1=b ∧ run x 25743 1=a :=
  ⟨(read a b 63 (by decide)).1,(read a b 64 (by decide)).1,
    (read a b 65 (by decide)).1,(read a b 68 (by decide)).1,
    (read a b 69 (by decide)).1⟩

theorem branch (a b : Bool) (n : Nat) (hn : n<72) :
    let z := run (seedRow a b) (373*n+36)
    (In z (-19) true ↔ signal a b n=true) ∧ (Out z (-11) false ↔ signal a b n=false) := by
  have e := Plan.branch (checked a b) n hn
  rw [show (stream a b).testBit n=signal a b n from table a b ⟨n,hn⟩] at e
  exact e

end Rule30.Sensor.Plan.Adder
