import Rule30.BobbinRelayRailTwinStageRenewRun

/-!
Forward return of a suffix implies eventual spatial periodicity. This
works for any two ordinary times and any positive shift in moving rays.
The proof uses left permutivity to recover the last input bit of a window.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

theorem recoverLast (x : Tape) (t p i : Nat) (lo : 2*t≤i)
    (h : ∀j,j<i → i≤j+2*t → x (j+p)=x j)
    (e : steps x t (i+p)=steps x t i) : x (i+p)=x i := by
  induction t with
  | zero => exact e
  | succ t ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    have a := Rec.window x t p j (by omega) (fun r s z => h r (by omega) (by omega))
    have b := Rec.window x t p (j+1) (by omega) (fun r s z => h r (by omega) (by omega))
    apply ih (by omega) (fun r s z => h r s (by omega))
    rw [steps,show 2+j+p=j+p+2 by omega,show 2+j=j+2 by omega,push,push,
      show j+p+1=j+1+p by omega,a,b] at e
    rw [show 2+j+p=j+p+2 by omega,show 2+j=j+2 by omega]
    exact Bool.xor_left_inj.mp e

private def code (x : Tape) (b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 2*code x b i+(x (b+i)).toNat

private theorem short (x : Tape) (b k : Nat) : code x b k<2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    have : (x (b+k)).toNat≤1 := by cases x (b+k) <;> decide
    rw [code,Nat.pow_succ];omega

private theorem same {x : Tape} {b c k : Nat} (h : code x b k=code x c k)
    (i : Nat) (hi : i<k) : x (b+i)=x (c+i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [code,code] at h
    have e : code x b k=code x c k ∧ x (b+k)=x (c+k) := by
      cases l : x (b+k) <;> cases r : x (c+k) <;>
        rw [l,r] at h <;> simp [Bool.toNat] at h <;> first | omega | exact ⟨by omega,rfl⟩
    by_cases a : i=k
    · subst i;exact e.2
    exact ih e.1 (by omega)

theorem periodic {x : Tape} {n l t u : Nat} (lt : t≤u) (pos : 0<l)
    (h : drop (steps x u) (n+l)=drop (steps x t) n) :
    ∃ b p,0<p ∧ b+p≤2^(n+l+2*u) ∧ Repeats x b p := by
  obtain ⟨b,c,lower,upper,eq⟩ := Cascade.duplicate (2^(n+l+2*u))
    (fun b => code x b (n+l+2*u)) (fun b => short _ _ _)
  refine ⟨b,c-b,by omega,by omega,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro lo
    by_cases early : i<b+(n+l+2*u)
    · have e := same eq (i-b) (by omega)
      rw [show b+(i-b)=i by omega,show c+(i-b)=i+(c-b) by omega] at e
      exact e.symm
    apply recoverLast x u (c-b) i (by omega) (fun j s z => ih j s (by omega))
    have a := congrFun h (i-(n+l))
    have d := congrFun h (i-(n+l)+(c-b))
    rw [drop,drop,show n+l+(i-(n+l))=i by omega,show n+(i-(n+l))=i-l by omega] at a
    rw [drop,drop,show n+l+(i-(n+l)+(c-b))=i+(c-b) by omega,
      show n+(i-(n+l)+(c-b))=i-l+(c-b) by omega] at d
    rw [a,d]
    exact Rec.window x t (c-b) (i-l) (by omega) (fun j s z => ih j (by omega) (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
