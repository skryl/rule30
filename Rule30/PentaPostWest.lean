import Rule30.PentaPostRegister

/-! For fixed requested times, the mask would give a synchronous
inverse to the column map. Running it at two translated origins would
then deliver the impossible finite-state eastern prediction. -/
namespace Rule30.Penta.Post
set_option Elab.async false

def beyond (x : Row) (k : Nat) : Row := fun i => x (i+↑k)

variable {x y : Row} {D n k m : Nat}

theorem beyond_clear (a : Clear x) (k : Nat) : Clear (beyond x k) :=
  fun i h => a _ (by omega)

theorem beyond_small (a : Bounded x) (k : Nat) : Bounded (beyond x k) := by
  obtain ⟨b,h⟩ := a
  refine ⟨b+k,fun i l => ?_⟩
  rw [beyond,show -(i:Int)+k= -↑(i-k) by omega,h _ (by omega)]

theorem translated (x : Row) (k d : Nat) :
    trace (beyond x k) d=run x d ↑k := by
  unfold trace beyond
  rw [TrackOrigin.shifted];simp

theorem coincident (a : Clear x) (k d T : Nat) :
    read (trace (beyond x k)) (d+k) T = read (trace x) d T := by
  rw [exact (beyond_clear a _),exact a]
  unfold beyond
  rw [TrackOrigin.shifted]
  change run x T (↑T-↑(d+k)+(k:Int))=_
  rw [show ↑T-↑(d+k)+(k:Int)=↑T-d by omega]

theorem joint_small {a b : Nat} (u : a<m) (v : b<m) : a*m+b<m*m := by
  have h := Nat.mul_le_mul_right m u
  rw [Nat.succ_mul] at h
  omega

theorem joint_eq {a b c d : Nat} (u : b<m) (v : d<m) (e : a*m+b=c*m+d) :
    a=c ∧ b=d := by
  rcases Nat.lt_trichotomy a c with h|h|h
  · have l := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at l
    omega
  · subst c;omega
  have l := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at l
  omega

theorem past_clock (p : 0<k) (cut : Nat) (b : Meter m)
    (T : Nat → Nat) (periodic : ∀d≥cut,T (d+k)=T d)
    (mask : Nat → Nat → Bool) :
    ¬∀x,Clear x → Bounded x → ∀d≥cut,
      mask d (b.code x d)=polarity (trace x) d (T d) := by
  intro h
  let code (x : Row) (d : Nat) := b.code x d*m+b.code (beyond x k) (d+k)
  have limit x d : code x d<m*m := joint_small (b.bound _ _) (b.bound _ _)
  let D := cut+2*k+m*m
  obtain ⟨x,y,n,a,f,c,g,l,_,e,u,z⟩ := clash p cut code limit
  change D≤n at l
  have ax := beyond_clear a k
  have fx := beyond_small f k
  have cy := beyond_clear c k
  have gy := beyond_small g k
  obtain ⟨start,offset⟩ := joint_eq (b.bound _ _) (b.bound _ _) e
  have eq (d : Nat) (r : D≤d) (s : d≤n) :
      trace (beyond x k) (d+k)=trace (beyond y k) (d+k) := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      have w : cut≤d := by unfold D at r;omega
      have same := b.forward a f c g start r (fun i a' b' => u i a' (by omega))
      have shift : b.code (beyond x k) (d+k)=b.code (beyond y k) (d+k) := by
        rcases Nat.eq_or_lt_of_le r with y|v
        · rw [←y]; exact offset
        rw [show d+k=(d-1+k)+1 by omega]
        have q := ih (d-1) (by omega) (by omega) (by omega)
        have states := b.forward ax fx cy gy offset (show D+k≤d-1+k by omega)
          (fun i a' b' => by
            have t : D≤i-k := by omega
            have j : i-k≤n := by omega
            simpa [Nat.sub_add_cancel (by omega : k≤i)] using ih (i-k) (by omega) t j)
        exact b.step ax fx cy gy states q
      have w' : cut≤d+k := by omega
      have na := coincident a k d (T d)
      have nc := coincident c k d (T d)
      rw [read,read,←h x a f _ w,←periodic _ w,←h _ ax fx _ w',shift,same,u _ r s] at na
      rw [read,read,←h y c g _ w,←periodic _ w,←h _ cy gy _ w',←na,
        Bool.xor_left_inj] at nc
      exact nc.symm
  apply z
  simpa only [translated] using eq n l (Nat.le_refl _)

theorem no_inverse (cut : Nat) (b : Meter m) (mask : Nat → Nat → Bool) :
    ¬∀x,Clear x → Bounded x → ∀d≥cut,
      (trace x d ^^ mask d (b.code x d))=x (-↑d) := by
  intro h
  apply past_clock (k:=1) (by decide) cut b (fun _ => 0) (fun _ _ => rfl) mask
  intro x a f d l
  have e := (h x a f d l).trans (word_at a d).symm
  rw [word,read,Bool.xor_right_inj] at e
  exact e

end Rule30.Penta.Post
