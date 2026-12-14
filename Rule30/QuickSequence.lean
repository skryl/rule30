import Rule30.QuickCapture

/-!
A linear-time certificate checker for a sequence of transfers.
The function to be checked receives the number of remaining transfers
after this one, the absolute tick and the bit. It never changes the orbit.
-/
namespace Rule30.Quick.Return

private def hi (x : Nat) := ((x <<< 1) ||| 1) ^^^ (x ||| (x >>> 1))
private def low (x : Nat) := ((x <<< 1) ||| 0) ^^^ (x ||| (x >>> 1))

/-- Unroll one pass to reduce kernel evaluation time. -/
def leap (x : Nat) := low (hi (hi (hi (hi (hi (hi (hi x)))))))

theorem leap_eq (x : Nat) : leap x=Quick.next x := by
  rfl

def verify (test : Nat → Nat → Bool → Bool) (x i t : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    if transfer x then
      test i t (x.testBit 3) && (i==0 || verify test (leap x) (i-1) (t+8) k)
    else verify test (leap x) i (t+8) k

variable {x : Nat}

theorem one_pass (r : Ready x) : count (row x) 8=(transfer x).toNat := by
  have h : count (run (row x) 1) 7=0 := by
    apply count_zero
    intro j hj
    rw [←run_add,detect r,decide_eq_false (by omega : ¬(1+j)%8=0),Bool.false_and]
  rw [show 8=1+7 by decide,count_add,h,count,run,marker r];simp [count]

theorem tail (r : Ready x) (n : Nat) :
    due x ((transfer x).toNat+n)=8+due (Quick.next x) n ∧
    read x ((transfer x).toNat+n)=read (Quick.next x) n := by
  have a := sample r ((transfer x).toNat+n)
  have b := (sample r.next n).after r.pass (one_pass r)
  have l := unique a.2.1 b.2.1 (a.1.trans b.1.symm)
  exact ⟨l,by rw [←a.2.2.1,l,b.2.2.1]⟩

theorem sound {test : Nat → Nat → Bool → Bool} {i t k : Nat} (r : Ready x)
    (h : verify test x i t k=true) (j : Nat) (l : j≤i) :
    test (i-j) (t+due x j) (read x j)=true := by
  induction k generalizing x i t j with
  | zero => contradiction
  | succ k ih =>
    rw [verify,leap_eq] at h
    by_cases e : transfer x=true
    · rw [if_pos e,Bool.and_eq_true] at h
      cases j with
      | zero =>
        have a : locate x=x ∧ delay x=0 := by
          have d : delay x=0 := by rw [delay,skip,if_pos e]
          rw [locate,d,word]; exact ⟨rfl,rfl⟩
        simpa [due,read,a.1,a.2,visit,rounds] using h.1
      | succ n =>
        have z := h.2
        rw [beq_eq_false_iff_ne.mpr (by omega : i≠0),Bool.false_or] at z
        have m := tail r n
        rw [e,Bool.toNat_true,Nat.add_comm 1] at m
        rw [m.1,m.2,←Nat.add_assoc,show i-(n+1)=i-1-n by omega]
        exact ih r.next z n (by omega)
    · rw [if_neg e] at h
      have m := tail r j
      rw [Bool.eq_false_iff.mpr e,Bool.toNat_false,Nat.zero_add] at m
      rw [m.1,m.2,←Nat.add_assoc]
      exact ih r.next h j l

end Rule30.Quick.Return
