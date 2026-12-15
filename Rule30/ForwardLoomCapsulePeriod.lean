import Rule30.ForwardLoomCapsule

/-! A periodic prefix of arbitrary length needs only 533
individual comparisons and one shifted word equality. -/
namespace Rule30.ForwardLoom.Capsule

theorem periodBits {a w i : Nat}
    (h : (a>>>533)%2^(w-533)=a%2^(w-533)) (l : i<w) :
    a.testBit i=a.testBit (i%533) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : i<533
    · rw [Nat.mod_eq_of_lt k]
    have q := congrArg (fun x => Nat.testBit x (i-533)) h
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : i-533<w-533),
      Bool.true_and,Nat.testBit_shiftRight,show 533+(i-533)=i by omega] at q
    exact q.trans ((ih (i-533) (by omega) (by omega)).trans
      (congrArg _ (Nat.mod_eq_sub_mod (by omega : 533≤i)).symm))

theorem floor {p n a : Nat} (u : 533≤41*n)
    (h : (a>>>533)%2^(41*n-533)=a%2^(41*n-533))
    (q : ∀ i : Fin 533,a.testBit i.val=Beacon.terrain p (41*n-i.val-1)) :
    Beacon.recovers p n a := by
  intro i
  have v := q ⟨(41*n-i.val-1)%533,by omega⟩
  dsimp only at v
  rw [periodBits h (by omega),v,Beacon.terrain,Beacon.terrain]
  congr 2
  omega

end Rule30.ForwardLoom.Capsule
