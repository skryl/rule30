import Rule30.CompassRadixCounter

/-!
Each digit, including its configured maximum, can be recovered from
the current rank with no reference to earlier commands.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (gray index)

def maximum (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if (gray n).testBit (i+1) then maximum n i else i+1

def digit (w n : Nat) :=
  let k := index (gray n)
  let m := maximum n w
  if n.testBit m then m-k else k

theorem located {w m k : Nat} (a : m≤w) (b : k≤m) (h : Nat) :
    maximum (field w m k h) w=m := by
  let n := field w m k h
  have d (i : Nat) (u : m≤i) (v : i≤w) : maximum n i=m := by
    induction i with
    | zero => rw [maximum];omega
    | succ i ih =>
      rw [maximum]
      by_cases z : m=i+1
      · have t : (gray n).testBit (i+1)=false := by
          rw [←z,data _ _ _ _ (Nat.le_refl _),decide_eq_false (by omega)]
        rw [t,if_neg (by decide),z]
      have g : (gray n).testBit (i+1)=true := mask _ _ _ _ (by omega) v
      rw [g,if_pos rfl,ih (by omega) (by omega)]
  exact d w a (Nat.le_refl _)

theorem found {m k : Nat} (b : k≤m) (w h : Nat) :
    index (gray (field w m k h))=k := by
  let n := gray (field w m k h)
  by_cases u : k<index n
  · have p := Sweep.small u
    rw [data _ _ _ _ b,decide_eq_false (by omega)] at p;contradiction
  by_cases v : index n<k
  · have p := Sweep.zero (n:=n) rfl
    unfold n at p
    rw [data _ _ _ _ (by change index n≤m;omega),decide_eq_true v] at p;contradiction
  exact (show index n=k by omega)

theorem count {m d : Nat} (b : d≤m) (w h : Nat) : ones w m d h≤m := by
  rw [ones];split <;> omega

theorem decoded {w m d : Nat} (a : m≤w) (b : d≤m) (h : Nat) :
    maximum (block w m d h) w=m ∧ digit w (block w m d h)=d := by
  have p := count b w h
  refine ⟨located a p h,?_⟩
  rw [digit,block,found p,located a p,edge p (by omega),ones]
  cases sign w m h <;> simp <;> omega

theorem first {w : Nat} (a : 0<w) (p : Program) (c : Nat) :
    maximum (rank w p c) w=top w p ∧ digit w (rank w p c)=c%(top w p+1) := by
  rw [opened a]
  exact decoded (fits a p) (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) _

end Rule30.Rotor.Front.Pair.Compass.Radix
