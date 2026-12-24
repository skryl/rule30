import Rule30.CouplerStripeSelectBankVoteDepthGap

/-! Every positive launch on either seed has a marker.
The extra four western cells in the return proof settle the
only exceptional short cases. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {p : Bool} {n : Nat}

theorem small (p : Bool) (n : Nat) (d : Nat) (l : 0<d) (u : d≤4)
    (v : epoch p n (-↑d)=true) (e : ∀i : Int,-↑d<i → i<0 → epoch p n i=false) :
    d=3 ∧ (epoch p n 1=true ∨ epoch p n (-4)=true) := by
  obtain ⟨a,b,c,g⟩ := near p n
  have m : d=3 := by
    by_cases f : d=1
    · rw [show -(↑d:Int)= -1 by omega,a] at v
      contradiction
    by_cases f' : d=2
    · rw [show -(↑d:Int)= -2 by omega,b] at v
      contradiction
    by_cases h : d=4
    · have z : odd n=false := c.symm.trans (e (-3) (by omega) (by decide))
      rw [show -(↑d:Int)= -4 by omega,g,z,Bool.false_and] at v
      contradiction
    omega
  rw [show -(↑d:Int)= -3 by omega,c] at v
  rw [g,(vote p n).entry.1,bit,v]
  cases p <;> simp [m]

theorem existsGap (p : Bool) (n : Nat) (l : 0<n) :
    ∃k a,k≤4096*n ∧ Gap (epoch p n) k a := by
  have g : epoch p n (-(↑(8192*n:Nat):Int))=true := by
    rw [epoch,show -(↑(8192*n:Nat):Int)= -2*↑(4096*n:Nat) by omega,far]
  obtain ⟨d,h,u,v,e⟩ := least (8192*n) (by omega) g
  have short := small p n d h
  have f : 3≤d := by
    by_cases i : d≤4
    · have := (short i v e).1
      omega
    omega
  let k := (d+1)/2
  let a := odd d
  have u' : spot k a= -↑d := by
    unfold k a odd spot
    by_cases b : d%2=1
    · rw [decide_eq_true b]
      simp only [Bool.toNat_true]
      omega
    rw [decide_eq_false b]
    simp only [Bool.toNat_false]
    omega
  refine ⟨k,a,by unfold k;omega,by unfold k;omega,by rw [u',v],?_,?_⟩
  · rw [u']
    exact e
  intro m
  obtain ⟨s,r⟩ := short (by unfold k at m;omega) v e
  rw [other,m]
  unfold a
  rw [s]
  exact ⟨rfl,r⟩

end Rule30.WriteChain.Select.Bank.Vote.Depth
