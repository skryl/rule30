import Rule30.WatchHeadCanalOctetCycle

/-! Rotate each eight-point bound over a whole period. All deletion
positions can now be compared on the same phase of the clock. -/
namespace Rule30.Cable.Octet

theorem average (g : Nat → Nat) (d N : Nat) (p : ∀i,g (i+N)=g i)
    (e : ∀k,1≤total (fun i => g (k+i*d)) 8) :
    N≤8*total g N := by
  have a := sum_le (fun _ => 1) _ N (fun k _ => e k)
  rw [sum_const,Nat.mul_one,exchange] at a
  have h : (fun i => total (fun k => g (k+i*d)) N)=(fun _ : Nat => total g N) := by
    funext i
    simp only [Nat.add_comm _ (i*d)]
    exact shift g N (i*d) p
  rw [h,sum_const] at a
  exact a

end Rule30.Cable.Octet
