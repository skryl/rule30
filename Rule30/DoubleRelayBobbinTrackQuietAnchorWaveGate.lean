import Rule30.DoubleRelayBobbinTrackQuietAnchorWavePeriod

/-! The four physical histories have identical effective keys
until the wave arrives. At the preceding tick, two neighboring
cells carry the two operands separately. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
open Watched.Control.Motion.Vault.Ray (walk hop readout letter Report)
open Watched.Control.Motion.Vault.Ray (hop_bit walked)
open Watched (Match)
set_option Elab.async false

def law (a b : Bool) := (!a && b)
def turn (k : Nat) := sweep k+5

private theorem six : ∀a b : Bool,∀j : Fin 6,
    readout (last a b) j.val=(phase j.val,true) := by decide +kernel

theorem blank_history (k : Nat) (a b : Bool) (z t : Nat) (g : t<depth k) :
    readout (seed k a b z) t=(phase t,true) := by
  by_cases l : t≤sweep k
  · exact clock _ _ _ l
  obtain ⟨j,rfl⟩ : ∃j,t=sweep k+j := ⟨t-sweep k,by omega⟩
  unfold depth at g
  have h := six a b ⟨j,by omega⟩
  have y : phase (sweep k+j)=phase j := by
    unfold phase sweep
    rw [show (10+4*k+j)%2=j%2 by omega]
  rw [readout,letter,localize _ _ _ _ _ 0 (by omega),localize _ _ _ _ _ 1 (by omega),y]
  exact h

theorem plain (t : Nat) : readout 2 t=(phase t,true) := by
  have a := clock t 0 t (Nat.le_refl _)
  rw [show stock t false 0=2 by simp [stock]] at a
  exact a

theorem blind (k d : Nat) (a b : Bool) (z : Nat) :
    Fork.west (depth k) d (seed k a b z)=Fork.west (depth k) d 2 := by
  apply Fork.prior
  exact fun t g => (blank_history _ _ _ _ _ g).trans (plain t).symm

theorem operands (k : Nat) (a b : Bool) (z : Nat) :
    let u := walk (seed k a b z) (turn k)
    u.testBit 0=true ∧ u.testBit 1= !b ∧ u.testBit 2=a := by
  dsimp only [turn]
  rw [localize _ _ _ _ _ 0 (by omega),localize _ _ _ _ _ 1 (by omega),
    localize _ _ _ _ _ 2 (by omega)]
  cases a <;> cases b <;> decide +kernel

theorem logic (a b : Bool) : localRule true (!b) a=law a b := by
  cases a <;> cases b <;> rfl

theorem result (k : Nat) (a b : Bool) (z : Nat) :
    (walk (seed k a b z) (depth k)).testBit 0=law a b := by
  obtain ⟨h,p,q⟩ := operands k a b z
  rw [show depth k=turn k+1 from rfl,walk,hop_bit,h,p,q,logic]

theorem positions (k : Nat) :
    2*depth k-9=2*sweep k+3 ∧ 2*depth k-2=2*sweep k+3+7 ∧
      2*depth k+1=2*sweep k+3+10 := by unfold depth;omega

theorem data (k : Nat) (a b : Bool) (z i : Nat) :
    (seed k a b z).testBit i=
    if i=1 then true else
    if i=2*depth k-9 then a else
    if i=2*depth k-2 then b else
    if 2*depth k+1≤i then z.testBit (i-(2*depth k+1)) else false := by
  obtain ⟨p,q,h⟩ := positions k
  rw [seed,p,q,h]
  let m := 2*sweep k+3
  have r : 2<m := by unfold m;omega
  by_cases t : i<m
  · rcases show i=0 ∨ i=1 ∨ 2≤i by omega with rfl|rfl|l
    · rw [(head _ _ _).1,if_neg (by decide),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    · rw [(head _ _ _).2,if_pos rfl]
    rw [blank _ _ _ _ l t,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  obtain ⟨j,rfl⟩ : ∃j,i=m+j := ⟨i-m,by omega⟩
  rw [show m+j=2*sweep k+3+j from rfl,high,if_neg (by omega)]
  have e : a.toNat+128*b.toNat<2^10 := by cases a <;> cases b <;> decide
  rw [payload,Nat.add_comm (a.toNat+128*b.toNat),show 1024=2^10 by decide,Nat.testBit_two_pow_mul_add _ e]
  by_cases u : j<10
  · rw [if_pos u,if_neg (by omega : ¬2*sweep k+3+10≤2*sweep k+3+j)]
    simp only [show 2*sweep k+3+j=2*sweep k+3 ↔ j=0 by omega,
      show 2*sweep k+3+j=2*sweep k+3+7 ↔ j=7 by omega]
    exact (show ∀a b : Bool,∀j : Fin 10,
      (a.toNat+128*b.toNat).testBit j.val=(if j.val=0 then a else
        if j.val=7 then b else false) by decide +kernel) a b ⟨j,u⟩
  rw [if_neg u,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show 2*sweep k+3+j-(2*sweep k+3+10)=j-10 by omega]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
