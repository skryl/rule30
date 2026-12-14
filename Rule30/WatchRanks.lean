import Rule30.WatchMachine

/-!
The infinite 5,3 loop has two finite sets of safe prefixes.
All bits beyond these prefixes are arbitrary.
-/
namespace Rule30.Watched.Control

theorem high_match {x y n : Nat} (k : Nat) (h : Match x y (n+k)) :
    Match (high k x) (high k y) n := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih => exact ih (h.tick true)

theorem act_match {x y n : Nat} (k : Nat) (h : Match x y (n+k+1)) :
    Match (act k x) (act k y) n := high_match _ (h.tick false)

def A : List Nat :=
  [164,420,676,1188,1700,2212,2724,3236,3748,4260,4516,4772,5284,5796,6052,
   6308,6564,6820,7332,7844,8100]
def B : List Nat :=
  [170,426,682,1194,2218,3498,4266,4522,4778,5290,6314,6570,7338]

def Stable (x : Nat) := x%2^13∈A

set_option maxHeartbeats 2000000 in
private theorem a : ∀ z∈A, z.testBit 0=false ∧
    ∀ j : Fin 64, act 5 (z+8192*j.val)%2^13∈B := by decide +kernel

private theorem b : ∀ z∈B, z.testBit 0=false ∧
    ∀ j : Fin 16, act 3 (z+8192*j.val)%2^13∈A := by decide +kernel

theorem cycle {x : Nat} (h : Stable x) :
    Gap (launch [] x) 10 (launch [] (act 3 (act 5 x))) ∧ Stable (act 3 (act 5 x)) := by
  obtain ⟨ha,hb⟩ := a _ h
  have u := hb ⟨(x/8192)%64,by omega⟩
  change act 5 (x%8192+8192*((x/8192)%64))%2^13∈B at u
  rw [show x%8192+8192*((x/8192)%64)=x%2^(13+5+1) by omega,
    ← (act_match 5 (initial x (13+5+1))).clip] at u
  obtain ⟨hc,hd⟩ := b _ u
  let y := act 5 x
  have v := hd ⟨(y/8192)%16,by omega⟩
  change act 3 (y%8192+8192*((y/8192)%16))%2^13∈A at v
  rw [show y%8192+8192*((y/8192)%16)=y%2^(13+3+1) by omega,
    ← (act_match 3 (initial y (13+3+1))).clip] at v
  have p := jump [] x ((initial x 13 0 (by decide)).trans ha)
  have q := jump [3] y ((initial y 13 0 (by decide)).trans hc)
  exact ⟨p.trans q,v⟩

theorem Stable.silent {x : Nat} (h : Stable x) : ¬ alarm.eventually (launch [] x) := by
  rintro ⟨t,f⟩
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    obtain ⟨p,q⟩ := cycle h
    by_cases lt : t<10
    · exact p.silent t lt f
    apply ih (t-10) (by omega) q
    rw [←p.eq,←run_add,Nat.add_sub_of_le (by omega)]
    exact f

theorem from_locked {w : Nat} (h : Locked w) (c : w%16=2) : Stable (w <<< 1) := by
  have t : ∀ z∈zone, z%16=2 → z*2∈A := by decide +kernel
  have m := t _ h (by omega)
  unfold Stable
  rw [Nat.shiftLeft_eq,show w*2^1%2^13=w%2^12*2 by omega]
  exact m

end Rule30.Watched.Control
