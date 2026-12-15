import Rule30.WatchHeadCanalOctetCount

/-! Two possible deletions produce shifts by seven or eight units.
Among eight consecutive phases spaced by one unit at least one
deletion agrees with the undefected bit. -/
namespace Rule30.Cable.Octet

def common (a b c : Bool) := if a=b ∨ a=c then 1 else 0

theorem transfer {a b c : Bool} (l : a≠c) (r : b≠c) : a=b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem window (f g h : Nat → Bool) (d : Nat)
    (a : ∀i,g (i+7*d)=f i) (b : ∀i,h (i+d)=g i) (k : Nat) :
    1≤total (fun i => common (f (k+i*d)) (g (k+i*d)) (h (k+i*d))) 8 := by
  let y := fun i => common (f (k+i*d)) (g (k+i*d)) (h (k+i*d))
  apply Nat.le_of_not_gt
  intro v
  have z (i : Nat) (l : i<8) :
      f (k+i*d)≠g (k+i*d) ∧ f (k+i*d)≠h (k+i*d) := by
    have r (m : Nat) (l : i<m) : y i≤total y m := by
      induction m with
      | zero => omega
      | succ m ih =>
        rw [total]
        by_cases q : i=m
        · rw [q];omega
        have := ih (by omega)
        omega
    have q := Nat.lt_of_le_of_lt (r 8 l) v
    simp [y,common] at q
    exact q
  have e (j : Nat) (l : j≤7) : f (k+j*d)=f k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have u := (z (j+1) (by omega)).2
      rw [Nat.succ_mul,←Nat.add_assoc,b] at u
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact (transfer u (z j (by omega)).1).trans (ih (by omega))
  exact (z 7 (by decide)).1 ((e 7 (by decide)).trans (a k).symm)

end Rule30.Cable.Octet
