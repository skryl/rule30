import Rule30.DoubleRelayBobbinTrackQuietAnchorForkRoute

/-! A two-cell oscillator waits for the leading edge of
a remote wave. In the moving frame the gap closes by
two sites every tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
open Watched.Control.Motion.Vault.Ray (walk hop readout letter Report)
open Watched.Control.Motion.Vault.Ray (hop_bit walked)
open Watched (Match)
set_option Elab.async false

def stock (m : Nat) (z : Bool) (u : Nat) := (2+z.toNat) ||| (u <<< (2*m+3))
def next (u : Nat) := (u <<< 2) ^^^ ((u <<< 1) ||| u)
def edge (u : Nat) : Nat → Nat
  | 0 => u
  | t+1 => next (edge u t)
def phase (t : Nat) := decide (t%2=1)

theorem head (m : Nat) (z : Bool) (u : Nat) :
    (stock m z u).testBit 0=z ∧ (stock m z u).testBit 1=true := by
  simp only [stock,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false
    (by omega : ¬0≥2*m+3),decide_eq_false (by omega : ¬1≥2*m+3),Bool.false_and,Bool.or_false]
  cases z <;> decide

theorem past (m : Nat) (z : Bool) (u j : Nat) (l : 2≤j) :
    (stock m z u).testBit j=(u <<< (2*m+3)).testBit j := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) l
  have f : 2+z.toNat<2^j := by cases z <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [stock,Nat.testBit_or,Nat.testBit_lt_two_pow f,Bool.false_or]

theorem high (m : Nat) (z : Bool) (u j : Nat) :
    (stock m z u).testBit (2*m+3+j)=u.testBit j := by
  rw [past _ _ _ _ (by omega),Nat.testBit_shiftLeft,
    decide_eq_true (by omega : 2*m+3+j≥2*m+3),Bool.true_and,Nat.add_sub_cancel_left]

theorem blank (m : Nat) (z : Bool) (u j : Nat) (l : 2≤j) (r : j<2*m+3) :
    (stock m z u).testBit j=false := by
  rw [past _ _ _ _ l,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬j≥2*m+3),Bool.false_and]

theorem step (m : Nat) (z : Bool) (u : Nat) :
    hop (stock (m+1) z u)=stock m (!z) (next u) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [hop_bit]
  by_cases e : j<2*m+3
  · rcases show j=0 ∨ j=1 ∨ 2≤j by omega with rfl|rfl|l
    · rw [(head _ _ _).1,(head _ _ _).2,(head _ _ _).1]
      simp [localRule]
    · rw [(head _ _ _).2,blank (m+1) _ _ _ (by omega) (by omega),
        blank (m+1) _ _ _ (by omega) (by omega),(head _ _ _).2]
      rfl
    rw [blank _ _ _ _ l (by omega),blank _ _ _ _ (by omega) (by omega),
      blank _ _ _ _ (by omega) (by omega),blank _ _ _ _ l e]
    rfl
  obtain ⟨i,rfl⟩ : ∃i,j=2*m+3+i := ⟨j-(2*m+3),by omega⟩
  rw [high,past _ _ _ _ (by omega),past _ _ _ _ (by omega),past _ _ _ _ (by omega)]
  simp only [next,localRule,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_or]
  rw [show decide (2*m+3+i≥2*(m+1)+3)=decide (i≥2) by simp only [decide_eq_decide];omega,
    show decide (2*m+3+i+1≥2*(m+1)+3)=decide (i≥1) by simp only [decide_eq_decide];omega,
    decide_eq_true (by omega : 2*m+3+i+2≥2*(m+1)+3),
    show 2*m+3+i-(2*(m+1)+3)=i-2 by omega,
    show 2*m+3+i+1-(2*(m+1)+3)=i-1 by omega,
    show 2*m+3+i+2-(2*(m+1)+3)=i by omega,Bool.true_and]

theorem advance (m t u : Nat) :
    walk (stock (m+t) false u) t=stock m (phase t) (edge u t) := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [walk,show m+t.succ=m+1+t by omega,ih,step,edge,
      show phase (t+1)= !phase t by
        by_cases g : t%2=1
        · simp [phase,g,show (t+1)%2≠1 by omega]
        simp [phase,g,show (t+1)%2=1 by omega]]

theorem clock (m u t : Nat) (l : t≤m) :
    readout (stock m false u) t=(phase t,true) := by
  obtain ⟨j,rfl⟩ : ∃j,m=j+t := ⟨m-t,by omega⟩
  rw [readout,advance,letter,(head _ _ _).1,(head _ _ _).2,Bool.or_true]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
