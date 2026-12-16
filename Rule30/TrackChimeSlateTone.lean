import Rule30.TrackChimeSlateRank

/-! Passes between flags start with a zero label and use precisely
the one-beat increments. At every firing this extracts both the
command and the table phase. -/
namespace Rule30.TrackChime.Slate
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def tone (n : Nat) : Nat → Fin (Snap.modulus p)
  | 0 => ⟨0,Snap.positive p⟩
  | j+1 => if boost p w j n then Snap.inc p (tone n j) else tone n j

theorem initial (n : Nat) :
    tone p w n 0=Snap.color p w (origin p w) := by
  have h := Nat.mod_add_div (origin p w) (Snap.modulus p)
  have y : origin p w+Snap.modulus p-origin p w%Snap.modulus p=
      Snap.modulus p*(origin p w/Snap.modulus p+1) := by
    rw [Nat.mul_succ]
    omega
  apply Fin.ext
  change 0=(origin p w+Snap.modulus p-origin p w%Snap.modulus p)%Snap.modulus p
  rw [y,Nat.mul_mod_right]

theorem band (n u v : Nat) (l : u≤v)
    (h : ∀j,u≤j → j<v → ∀k,¬tap p w j k) : tone p w n v=tone p w n u := by
  induction v with
  | zero => rw [show u=0 by omega]
  | succ v ih =>
    by_cases e : u=v+1
    · rw [e]
    have b : boost p w v n≠true := by
      intro a
      obtain ⟨k,r⟩ := loaded n v a
      exact h v (by omega) (by omega) k r
    rw [tone,if_neg b,ih (by omega) (fun j x y => h j x (by omega))]

theorem counted {k n : Nat} (l : origin p w≤k) (d : 2^k ∣ n) (b : 0<n) :
    ∀j,origin p w+j=(Sieve.field p w).distance k → tone p w n j=Snap.color p w k := by
  induction l with
  | refl =>
    intro j h
    rw [band p w n 0 j (by omega),initial p w]
    rintro i _ g k ⟨z,r⟩
    by_cases e : k=origin p w
    · rw [e] at r;omega
    have := Sieve.strict (Sieve.field p w) (show origin p w<k by omega)
    omega
  | @step k l ih =>
    change origin p w≤k at l
    intro j h
    obtain ⟨u,z⟩ := Nat.exists_eq_add_of_le (show origin p w≤(Sieve.field p w).distance k from
      Nat.le_trans (space p w) (by
        by_cases e : k=origin p w
        · rw [e];exact Nat.le_refl _
        exact Nat.le_of_lt (Sieve.strict (Sieve.field p w) (by omega))))
    have f := Sieve.strict (Sieve.field p w) (Nat.lt_succ_self k)
    have g := jump (show tap p w u k from ⟨l,z.symm⟩) d b
    have q := ih (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ k)) d) u z.symm
    rw [band p w n (u+1) j (by omega),tone,if_pos g,q,Snap.nextColor]
    rintro i x y a ⟨_,r⟩
    by_cases e : a=k
    · rw [e] at r;omega
    by_cases o : a=k.succ
    · rw [o] at r;omega
    by_cases t : a<k
    · have := Sieve.strict (Sieve.field p w) t;omega
    have := Sieve.strict (Sieve.field p w) (show k.succ<a by omega)
    omega

theorem translated (n j : Nat) (e : out p w n j=true) :
    tone p w n j=Snap.label p w n (origin p w+j) := by
  obtain ⟨k,⟨l,r⟩,d,b⟩ := fired p w n j e
  rw [counted p w l d b _ r,r,Snap.counted p w _ _ (Nat.le_of_dvd b d)]

end Rule30.TrackChime.Slate
