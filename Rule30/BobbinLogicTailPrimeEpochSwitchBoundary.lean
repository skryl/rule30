import Rule30.BobbinLogicTailPrimeEpochSwitchPass

/-!
Each higher digit has a hold followed by a flip. Two streams differing
in starting phase by one then agree on the old digit and disagree on
its next value. The same statement holds for the entire natural in
the corresponding arithmetic view.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
open Ruler.Tapped.Flow (Digital)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {f : Signals} {m n k : Nat}

def Boundary (f : Signals) (m n : Nat) :=
  f n m=f (n+1) m ∧ f (n+1) m≠f (n+2) m

private theorem hold (p : Digital f) (l : 0<m) (n : Nat) :
    ∃k<2^m,f (n+k) m=f (n+k+1) m := by
  apply Classical.byContradiction
  intro e
  have flip (k : Nat) (b : k<2^m) : f (n+k) m≠f (n+k+1) m :=
    fun q => e ⟨k,b,q⟩
  have two (j : Nat) (b : j*2≤2^m) : f (n+j*2) m=f n m := by
    induction j with
    | zero => rw [Nat.zero_mul,Nat.add_zero]
    | succ j ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      have a := flip (j*2) (by omega)
      have c := flip (j*2+1) (by omega)
      rw [←Nat.add_assoc] at c
      exact ((show ∀x y z : Bool,x≠y → y≠z → z=x by decide) _ _ _ a c).trans (ih (by omega))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have r := two (2^d) (by rw [Nat.pow_succ];omega)
  rw [←Nat.pow_succ,p] at r
  exact (show ∀b : Bool,(!b)≠b by decide) _ r

private theorem turn (v : Nat → Bool) (a b : Nat) (l : a<b)
    (h : v a=v (a+1)) (e : v a≠v b) :
    ∃k,a≤k ∧ k+2≤b ∧ v k=v (k+1) ∧ v (k+1)≠v (k+2) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    have q : a+1≠b := fun r => e (h.trans (congrArg v r))
    by_cases y : v a=v (b-1)
    · by_cases z : v a=v (b-2)
      · refine ⟨b-2,by omega,by omega,?_,?_⟩
        · rw [show b-2+1=b-1 by omega]
          exact z.symm.trans y
        rw [show b-2+1=b-1 by omega,show b-2+2=b by omega]
        exact fun f => e (y.trans f)
      have u : a≠b-2 := fun r => z (congrArg v r)
      obtain ⟨k,r,s,f,g⟩ := ih (b-2) (by omega) (by omega) z
      exact ⟨k,r,by omega,f,g⟩
    obtain ⟨k,r,s,f,g⟩ := ih (b-1) (by omega) (by omega) y
    exact ⟨k,r,by omega,f,g⟩

theorem advance_boundary (p : Digital f) (m n : Nat) :
    Boundary f m (n+2^m) ↔ Boundary f m n := by
  rw [Boundary,Boundary,Nat.add_right_comm n (2^m) 1,Nat.add_right_comm n (2^m) 2,
    p m n,p m (n+1),p m (n+2)]
  simp

theorem boundary (p : Digital f) (l : 0<m) (n : Nat) :
    ∃k<2^m,∀j,Boundary f m (n+k+2^m*j) := by
  obtain ⟨w,c,e⟩ := hold p l n
  have z : f (n+w) m≠f (n+w+2^m) m := by rw [p m (n+w)];simp
  obtain ⟨r,b,d,u,v⟩ := turn (fun t => f t m) (n+w) (n+w+2^m)
    (by have := Nat.two_pow_pos m;omega) e z
  have a : ∃k<2^m,Boundary f m (n+k) := by
    by_cases q : r<n+2^m
    · exact ⟨r-n,by omega,by rw [Nat.add_sub_of_le (by omega : n≤r)];exact ⟨u,v⟩⟩
    refine ⟨r-(n+2^m),by omega,(advance_boundary p _ _).mp ?_⟩
    rw [show n+(r-(n+2^m))+2^m=r by omega]
    exact ⟨u,v⟩
  obtain ⟨k,t,h⟩ := a
  refine ⟨k,t,fun j => ?_⟩
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,advance_boundary p];exact ih

theorem equal_held (p : Digital f) (h : Boundary f m n) :
    amount f m n=amount f m (n+1) ∧ amount f m (n+1)≠amount f m (n+2) := by
  have a := changed p m n
  have b := changed p m (n+1)
  rw [h.1,Bool.xor_self] at a
  have x := (show ∀a b : Bool,a≠b → (a ^^ b)=true by decide) _ _ h.2
  rw [x] at b
  exact ⟨(Classical.byContradiction fun q => by simp [q] at a : amount f m (n+1)=amount f m n).symm,
    Ne.symm (of_decide_eq_true b)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
