import Rule30.TrackQuorumScan

/-! A report bit in the intersection of two masks supplies two
actual witnesses. No short history counts as a temporal word. -/
namespace Rule30.TrackQuorum.Scan
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def survey (w : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,a,b => a &&& b
  | n+1,t,x,h,a,b =>
    let g := push w t x h
    survey w n (t+1) (act x) g (a ||| (1 <<< code w t x))
      (b ||| (if w≤t+1 then 1 <<< g else 0))

def seen (w n : Nat) := survey w n 0 (act start) 0 0 0

def Across (w t k : Nat) := ∃j,j<t ∧ Spatial w j k
def Down (w t k : Nat) := ∃j,w≤j ∧ j≤t ∧ History w j k

theorem mark {k i : Nat} (h : (1 <<< k : Nat).testBit i=true) : i=k := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at h
  exact (of_decide_eq_true h).symm

theorem sound {w t x hist a b k : Nat} (n : Nat)
    (r : RowAt (t+1) x) (l : History w t hist)
    (u : a.testBit k=true → Across w t k) (v : b.testBit k=true → Down w t k)
    (hit : (survey w n t x hist a b).testBit k=true) :
    Across w (t+n) k ∧ Down w (t+n) k := by
  induction n generalizing t x hist a b with
  | zero =>
    rw [survey,Nat.testBit_and,Bool.and_eq_true] at hit
    exact ⟨u hit.1,v hit.2⟩
  | succ n ih =>
    rw [survey] at hit
    rw [show t+(n+1)=t+1+n by omega]
    refine ih r.next (l.next r) ?_ ?_ hit
    · intro g
      rw [Nat.testBit_or,Bool.or_eq_true] at g
      rcases g with q | q
      · obtain ⟨j,h,e⟩ := u q
        exact ⟨j,by omega,e⟩
      rw [mark q]
      exact ⟨t,by omega,r.spatial w⟩
    · intro g
      rw [Nat.testBit_or,Bool.or_eq_true] at g
      rcases g with q | q
      · obtain ⟨j,h,d,e⟩ := v q
        exact ⟨j,h,by omega,e⟩
      by_cases z : w≤t+1
      · rw [if_pos z] at q
        rw [mark q]
        exact ⟨t+1,z,by omega,l.next r⟩
      simp [z] at q

theorem witnesses {w n k : Nat} (h : (seen w n).testBit k=true) :
    Across w n k ∧ Down w n k := by
  have zero : History w 0 0 := fun _ _ a => False.elim (by omega)
  simpa only [Nat.zero_add] using sound (a:=0) (b:=0) (k:=k) n origin.next zero
    (by simp) (by simp) h

theorem verified : seen 10 11385=ones 1024 := by decide +kernel

theorem coverage (k : Nat) (l : k<1024) : Across 10 11385 k ∧ Down 10 11385 k := by
  apply witnesses
  rw [verified,ones_bit,decide_eq_true l]

end Rule30.TrackQuorum.Scan
