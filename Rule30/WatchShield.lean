import Rule30.WatchRetention

/-!
Count consecutive seven-cell periods at the left end of the growing
word. A pass leaves every one of those periods unchanged if the
next word bit is zero. A one consumes a whole period, or reports
when the count is zero.
-/
namespace Rule30.Watched.Control.Edge

def block (x : Nat) := 50+128*x

def packed : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => block (packed n x)

def pass (x : Nat) := act 3 x

private theorem drop (x : Nat) (c : Bool) :
    tick c x >>> 7=tick (x.testBit 6) (x >>> 7) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_shiftRight,tick_next x _ 6,tick_zero,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  | succ i =>
    rw [Nat.testBit_shiftRight,show 7+(i+1)=7+i+1 by omega,tick_next,tick_next (x >>> 7)]
    simp only [Nat.testBit_shiftRight,Nat.add_assoc]

private theorem low (x : Nat) : block x%2^7=50 := by unfold block;omega

theorem blank (x : Nat) : (block x).testBit 0=false := Match.same (n:=7) (low x) 0 (by decide)

private theorem table : ∀ i : Fin 16, let z := 50+128*i.val
    z.testBit 6=false ∧
    (i.val%2=0 →
      (tick false z).testBit 6=true ∧
      (tick true (tick false z)).testBit 6=true ∧
      (tick true (tick true (tick false z))).testBit 6=true) ∧
    pass z%2^7=(if i.val%2=0 then 50 else 90) := by decide +kernel

private theorem parity (x : Nat) : x.testBit 0=false ↔ x%2=0 := by
  have t := initial x 1 0 (by decide)
  change x.testBit 0=(x%2).testBit 0 at t
  rw [t]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide

theorem marker (x : Nat) : pass (block x)%2^7=if x.testBit 0 then 90 else 50 := by
  have p := (table ⟨x%16,by omega⟩).2.2
  change pass (50+128*(x%16))%2^7=(if x%16%2=0 then 50 else 90) at p
  rw [show 50+128*(x%16)=block x%2^(7+3+1) by unfold block;omega,
    show x%16%2=x%2 by omega] at p
  have t : pass (block x)%2^7=pass (block x%2^(7+3+1))%2^7 :=
    (act_match 3 (initial (block x) (7+3+1))).clip
  rw [t,p]
  simp only [←parity]
  cases x.testBit 0 <;> rfl

theorem shielding {x : Nat} (h : x.testBit 0=false) : pass (block x)=block (pass x) := by
  obtain ⟨a,b,_⟩ := table ⟨x%16,by omega⟩
  obtain ⟨c,d,e⟩ := b (show (x%16)%2=0 by have := (parity x).mp h;omega)
  have t : Match (block x) (50+128*(x%16)) 11 := by
    rw [show 50+128*(x%16)=block x%2^11 by unfold block;omega]
    exact initial _ _
  have u := t.tick false
  have v := u.tick true
  have r := v.tick true
  have z : pass (block x) >>> 7=pass x := by
    have k : block x >>> 7=x := by rw [Nat.shiftRight_eq_div_pow,block];omega
    change tick true (tick true (tick true (tick false (block x)))) >>> 7=_
    rw [drop,drop,drop,drop,k,(t 6 (by decide)).trans a,(u 6 (by decide)).trans c,
      (v 6 (by decide)).trans d,(r 6 (by decide)).trans e];rfl
  rw [Nat.shiftRight_eq_div_pow] at z
  have m := marker x
  rw [h] at m
  have q := Nat.mod_add_div (pass (block x)) (2^7)
  rw [z,m] at q
  exact q.symm

theorem carry {x : Nat} (h : x.testBit 0=false) (n : Nat) :
    pass (packed n x)=packed n (pass x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p : (packed n x).testBit 0=false := by
      cases n with
      | zero => exact h
      | succ n => exact blank _
    rw [packed,shielding p,ih,packed]

end Rule30.Watched.Control.Edge
