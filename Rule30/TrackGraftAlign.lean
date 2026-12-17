import Rule30.TrackGraftMount

/-! The inverse preload uses an ordinary fixed periodic exterior.
The first 18 bits at phase zero synchronize the two preceding
bits of the inverse recurrence, whatever their initial values. -/
namespace Rule30.TrackGraft
open TrackBrake (West undo)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

def cycle (i : Nat) := RightMemory.col i 0
def resume (a b : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | n+2 => cycle n ^^ (resume a b (n+1) || resume a b n)

theorem wraps (n : Nat) : cycle n=cycle (n%101) := Marker.mod_col _ _

theorem difference (i : Nat) :
    cycle (i+11)=(cycle i ^^ (cycle (i+10) || cycle (i+9))) := by
  have a : ∀j : Fin 101,
      cycle (j.val+11)=(cycle j.val ^^ (cycle (j.val+10) || cycle (j.val+9))) := by
    decide +kernel
  have c := a ⟨i%101,by omega⟩
  dsimp only at c
  rw [wraps (i%101+11),wraps (i%101+10),wraps (i%101+9),
      show (i%101+11)%101=(i+11)%101 by omega,show (i%101+10)%101=(i+10)%101 by omega,
      show (i%101+9)%101=(i+9)%101 by omega,←wraps,←wraps i,←wraps,←wraps] at c
  exact c

theorem synchronized (a b : Bool) (i : Nat) (h : 18≤i) : resume a b i=cycle (i+9) := by
  have e : ∀p q : Bool,resume p q 18=cycle 27 ∧ resume p q 19=cycle 28 := by decide +kernel
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases u : i=18
    · subst i;exact (e a b).1
    by_cases l : i=19
    · subst i;exact (e a b).2
    obtain ⟨n,rfl⟩ : ∃n,i=n+2 := ⟨i-2,by omega⟩
    rw [resume,ih (n+1) (by omega) (by omega),ih n (by omega) (by omega)]
    exact (difference n).symm

theorem align (w : West) (n : Nat) (h : ∀i,w (n+i)=cycle i) (i : Nat) :
    undo w (n+i)=resume (undo w n) (undo w (n+1)) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 | 1 => rfl
    | k+2 =>
      rw [←Nat.add_assoc,undo,h,show n+k+1=n+(k+1) by omega,ih (k+1) (by omega),ih k (by omega),resume]

theorem sync_tail (w : West) (n p : Nat) (h : ∀i,n≤i → w i=cycle (i+p))
    (i : Nat) (l : n+118≤i) : undo w i=cycle (i+p+9) := by
  let m := n+(101-(n+p)%101)%101
  have r : n≤m := by unfold m;omega
  have a : (m+p)%101=0 := by unfold m;omega
  have e (j : Nat) : w (m+j)=cycle j := by
    rw [h _ (by omega),wraps,show (m+j+p)%101=j%101 by omega,←wraps]
  have q := align w m e (i-m)
  rw [Nat.add_sub_cancel' (by omega),synchronized _ _ _ (by unfold m;omega),
    wraps,show (i-m+9)%101=(i+p+9)%101 by omega,←wraps] at q
  exact q

end Rule30.TrackGraft
