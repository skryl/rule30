import Rule30.TransitSpacing

/-!
Feedback registers with taps at d and 2d give Rule 30 rows
sampled from every d-th position. An ordinary wave is the case d=1.
-/
namespace Rule30.Transit.Capacity
open Arithmetic Cuts

def Twisted (v : Tape) (k d : Nat) : Prop :=
  ∀ i, v (i+k) = (v i ^^ (v (i+d) || v (i+2*d)))

theorem twisted_one (v : Tape) (k : Nat) : Twisted v k 1 ↔ Wave v k := by
  simp only [Twisted,Wave,Nat.mul_one]

def decimate (v : Tape) (s d : Nat) : Tape := fun i => v (s+i*d)

theorem Twisted.inside {v : Tape} {k d : Nat} (w : Twisted v k d)
    (s N t i : Nat) (h : i+2*t < N) :
    (steps (cut (decimate v s d) N) t).val i = v (s+i*d+t*k) := by
  induction t generalizing i with
  | zero =>
    simp only [steps,cut,decimate,Nat.zero_mul,Nat.add_zero]
    rw [if_pos (by omega)]
  | succ t ih =>
    let z := steps (cut (decimate v s d) N) t
    change (z.val i ^^ (z.val (i+1) || z.val (i+2))) = _
    unfold z
    rw [ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega),
        Nat.succ_mul t k, ← Nat.add_assoc (s+i*d) (t*k),w,
        Nat.add_mul i 1 d,Nat.add_mul i 2 d,Nat.one_mul]
    rw [show s+(i*d+d)+t*k=s+i*d+t*k+d by omega,
      show s+(i*d+2*d)+t*k=s+i*d+t*k+2*d by omega]

theorem twisted_spaced {v : Tape} {m k d p s q : Nat} {x : X}
    (w : Twisted v k d) (pos : 0 < k) (per : ∀ i, v (i+p) = v i)
    (fst : ∀ i, i < m → x.val i = v (s+i*d))
    (snd : ∀ i, i < m → x.val i = v (s+i*d+(2*q+1)*k.gcd p)) :
    ∃ y t, Near m x y ∧ Near m x (steps y (2*t+1)) := by
  obtain ⟨t,r⟩ := odd_stride pos per q
  let N := m+2*(2*t+1)
  refine ⟨cut (decimate v s d) N,t,fun i hi => ?_,fun i hi => ?_⟩
  · change x.val i = if i < N then v (s+i*d) else false
    rw [if_pos (by unfold N;omega),fst i hi]
  rw [w.inside s N _ _ (by unfold N;omega)]
  rcases r with h|h
  · rw [h,fst i hi]
  rw [h,snd i hi]

/-- Each sampled row can have its own tap spacing, register order,
spatial period and initial phase. -/
def Sample (D : Nat) (a : Tape) : Prop :=
  ∃ v s k d p, Twisted v k (2*d+1) ∧ 0 < k ∧ 0 < p ∧
    (∀ i, v (i+p) = v i) ∧ k.gcd p ≤ D ∧ a = decimate v s (2*d+1)

theorem sample_of_wave {v : Tape} {k p D : Nat} (w : Wave v k) (hk : 0 < k)
    (hp : 0 < p) (per : ∀ i, v (i+p) = v i) (le : k.gcd p ≤ D) : Sample D v := by
  exact ⟨v,0,k,0,p,(twisted_one v k).mpr w,hk,hp,per,le,by funext i; simp [decimate]⟩

theorem Sample.repeat {a : Tape} {m s D q : Nat} {x : X} (h : Sample D a)
    (copies : ∀ j, j ≤ D → ∀ i, i < m → x.val i = a (s+(i+(2*q+1)*j))) :
    ∃ y t, Near m x y ∧ Near m x (steps y (2*t+1)) := by
  obtain ⟨v,b,k,d,p,w,hk,_,per,le,rfl⟩ := h
  have odd : 2*(2*q*d+q+d)+1 = (2*q+1)*(2*d+1) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add (2*q),Nat.mul_one,
      show 2*q*(2*d)=2*(2*q*d) by ac_rfl]
    omega
  apply twisted_spaced (x:=x) (s:=b+s*(2*d+1)) (q:=2*q*d+q+d) w hk per
  · intro i hi
    simpa [decimate,Nat.add_mul,Nat.add_assoc] using copies 0 (by omega) i hi
  intro i hi
  rw [odd,copies (k.gcd p) le i hi]
  unfold decimate
  rw [Nat.add_mul s,Nat.add_mul i]
  congr 1
  ac_rfl

end Rule30.Transit.Capacity
