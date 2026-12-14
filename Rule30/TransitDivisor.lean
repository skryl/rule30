import Rule30.TransitTwisted
import Rule30.TransitPairBound

/-!
If the finite actions are not all realizable, a register whose
period is not divisible by twice its order must omit one of two
specific pairs of words. Their separation can be chosen to lie
between a third and a half of the order, apart from the case of
an odd strided period where the first word is itself absent.
-/
namespace Rule30.Transit.Capacity
open Arithmetic Cuts PairBound

def Eligible (k : Nat) (a : Tape) : Prop :=
  ∃ v d p s, Twisted v k d ∧ 0 < p ∧ (∀ i, v (i+p) = v i) ∧
    ¬ 2*k ∣ p ∧ a = decimate v s d

theorem eligible_of_wave {v : Tape} {k p : Nat} (w : Wave v k)
    (hp : 0 < p) (per : ∀ i, v (i+p) = v i) (u : ¬ 2*k ∣ p) : Eligible k v := by
  exact ⟨v,1,p,0,(twisted_one v k).mpr w,hp,per,u,by funext i; simp [decimate]⟩

theorem twisted_reach {v : Tape} {k d p s h m : Nat} {x y : X} (w : Twisted v k d)
    (pos : 0 < k) (per : ∀ i, v (i+p) = v i) (div : k.gcd p ∣ h)
    (fst : ∀ i, i < m → x.val i = v (s+i*d))
    (snd : ∀ i, i < m → y.val i = v (s+(i+h)*d)) :
    ∃ z t, Near m x z ∧ Near m y (steps z t) := by
  obtain ⟨a,b,g⟩ := forward_gcd k p pos
  obtain ⟨c,e⟩ := div
  let t := a*(c*d)
  let N := m+2*t
  have eq : t*k = h*d + (b*(c*d))*p := by
    unfold t
    rw [Nat.mul_right_comm a _ k,g,Nat.add_mul,e,Nat.mul_assoc (k.gcd p) c d,
      Nat.mul_right_comm b p]
  refine ⟨cut (decimate v s d) N,t,fun i hi => ?_,fun i hi => ?_⟩
  · change x.val i = if i < N then v (s+i*d) else false
    rw [if_pos (by unfold N;omega),fst i hi]
  rw [w.inside s N t i (by unfold N;omega),eq,
    ← Nat.add_assoc (s+i*d),period_advance per,snd i hi,Nat.add_mul,Nat.add_assoc]

theorem divisor_band (k g : Nat) (pos : 0 < k) (dv : g ∣ k) (lt : g < k) :
    ∃ h, 0 < h ∧ g ∣ h ∧ k ≤ 3*h ∧ 2*h ≤ k := by
  obtain ⟨a,rfl⟩ := dv
  have u : 2 ≤ a := by
    by_cases h : a = 0
    · simp [h] at pos
    by_cases j : a = 1
    · simp [j] at lt
    omega
  have b : g*a ≤ 3*(g*(a/2)) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have c : 2*(g*(a/2)) ≤ g*a := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨g*(a/2),by omega,⟨_,rfl⟩,b,c⟩

def Blocked (m : Nat) (x y z : X) : Prop :=
  (∀ v t, Near m x v → Near m y (steps v t) → False) ∧
  (∀ v t, Near m z v → Near m z (steps v (2*t+1)) → False)

theorem blocked_of_failure (bad : ¬ Physical) :
    ∃ m x y z, 0 < m ∧ Blocked m x y z := by
  have nt : ¬ Transitive := fun h => bad (physical_iff.mpr h)
  have no : ¬ OddReturn := fun h => bad (odd_physical.mp h)
  apply Classical.byContradiction
  intro fail
  apply nt
  intro n l x y
  apply Classical.byContradiction
  intro reach
  apply no
  intro r z
  apply Classical.byContradiction
  intro odd
  exact fail ⟨n+l+r+1,x,y,z,by omega,
    fun v t p q => reach ⟨v,t,Near.mono p (by omega),Near.mono q (by omega)⟩,
    fun v t p q => odd ⟨v,t,Near.mono p (by omega),Near.mono q (by omega)⟩⟩

def distance (L j : Nat) := if j=0 then L else j
def tagged (x z : X) (j : Nat) := if j=0 then z.val else x.val

theorem Blocked.omission {m L k : Nat} {x y z : X} {a : Tape}
    (h : Blocked m x y z) (pos : 0 < k) (le : 3*L ≤ k) (e : Eligible k a) :
    ∃ j, j ≤ k ∧ L ≤ distance L j ∧ distance L j + L ≤ k ∧
      Avoids m (distance L j) (tagged x z j) (tagged y z j) a := by
  obtain ⟨v,d,p,s,w,_,per,notDiv,rfl⟩ := e
  by_cases full : k ∣ p
  · obtain ⟨r,eq⟩ := full
    have odd : r % 2 = 1 := by
      by_cases b : r % 2 = 1
      · exact b
      apply False.elim
      apply notDiv
      refine ⟨r/2,?_⟩
      rw [eq,Nat.mul_assoc,Nat.mul_left_comm,show 2*(r/2)=r by omega]
    have ep : (2*(r/2)+1)*k = p := by
      rw [show 2*(r/2)+1=r by omega, Nat.mul_comm,eq]
    refine ⟨0,by omega,by simp [distance],by simp [distance];omega,?_⟩
    intro j b
    let t := 2*(r/2)+1
    let S := s+j*d
    let N := m+2*t
    apply h.2 (cut (decimate v S d) N) (r/2)
    · intro i hi
      change z.val i = if i < N then v (S+i*d) else false
      rw [if_pos (by unfold N;omega)]
      have c := b.1 i hi
      simpa only [tagged,if_true,decimate,Nat.add_mul,← Nat.add_assoc,S] using c
    intro i hi
    rw [w.inside S N _ _ (by unfold N t;omega),ep,per]
    have c := b.1 i hi
    simpa only [tagged,if_true,decimate,Nat.add_mul,← Nat.add_assoc,S] using c
  have lt : k.gcd p < k := by
    have a := Nat.gcd_le_left p pos
    have b : k.gcd p ≠ k := fun eq => full (Nat.gcd_eq_left_iff_dvd.mp eq)
    omega
  obtain ⟨j,hj,dv,u,r⟩ := divisor_band k _ pos (Nat.gcd_dvd_left k p) lt
  have dis : distance L j = j := if_neg (by omega)
  refine ⟨j,by omega,by omega,by omega,?_⟩
  rw [dis]
  intro b f
  obtain ⟨v,t,g,o⟩ := twisted_reach (x:=x) (y:=y) (s:=s+b*d) (m:=m) w pos per dv
    (fun i hi => by simpa [tagged,decimate,Nat.ne_of_gt hj,Nat.add_mul,← Nat.add_assoc] using f.1 i hi)
    (fun i hi => by simpa [tagged,decimate,Nat.ne_of_gt hj,Nat.add_mul,← Nat.add_assoc] using f.2 i hi)
  exact h.1 v t g o

end Rule30.Transit.Capacity
