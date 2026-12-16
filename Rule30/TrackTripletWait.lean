import Rule30.TrackTripletClock

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime (twelve power weight next span value)
def extra (P : Word) :=
  body ((table P).rules ⟨5, by change 5 < 8;decide⟩)%35

theorem appendRule (P : Word) (k : Nat) :
    body ((table P).rules (cursor (table P) k))%35=weight (extra P) (k%8) := by
  suffices a : ∀p : Fin (table P).size,
      body ((table P).rules p)%35=weight (extra P) p.val from a (cursor (table P) k)
  rintro ⟨p,h⟩
  change p<8 at h
  have u : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change body [false,false,true,false,false,false,false,false,false,false,false,false]%35=8;decide +kernel
  · change body [false,false,false,true,false,false,false,false,false,false,false,false]%35=29;decide +kernel
  · change body [true,false,false,false,false,false,false,false]%35=27;decide +kernel
  · change body [false,true,false,false,false,false,false,false]%35=6;decide +kernel
  · change body Latch.suffix%35=8;decide +kernel
  · rfl
  · rfl
  · rfl

theorem highWait (a : samples P w k=true) :
    moment P w (k+1)%35 =
      (moment P w k + 22*2^(3*k) + weight (extra P) (k%8))%35 := by
  rw [advance,a,wait,production,if_pos rfl,skip,if_pos rfl,appmass]
  have h : 2^(arm P w k).extent*body ((table P).rules (cursor (table P) k))%35=
      weight (extra P) (k%8) := by
    rw [Nat.mul_mod,twelve (aligned ..),Nat.one_mul,Nat.mod_mod,appendRule]
  omega

theorem lowWait (a : samples P w k=false) :
    moment P w (k+1)=moment P w k+24*2^(3*k) := by
  rw [advance,a,wait,production,if_neg (by decide),body,Nat.mul_zero,headSkip]
  omega

theorem highLow (a : samples P w i=true)
    (silent : ∀m,i<m → m<i+(k+1) → samples P w m=false) :
    moment P w (i+(k+1))%35=
      (moment P w i+span (k+1)*2^(3*i)+weight (extra P) (i%8))%35 := by
  induction k with
  | zero => exact highWait a
  | succ k ih =>
    specialize ih (fun m g u => silent _ g (by omega))
    rw [←Nat.add_assoc,lowWait (silent _ (by omega) (by omega)),span,
      Nat.mul_add 3 i (k+1),Nat.pow_add,Nat.add_mul,Nat.mul_assoc 24,Nat.mul_comm (2^(3*i)) (2^(3*(k+1)))]
    omega

theorem increasing (P w : Word) (h : i<j) : moment P w i<moment P w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with g|rfl
    · exact Nat.lt_trans (ih g) (later P w j)
    exact later _ _ _

theorem gapValue (a : next (samples P w) i j) :
    (moment P w j-moment P w i)%35=value (extra P) (i%8) (j-i) := by
  have b := a.2.1
  obtain ⟨k,rfl⟩ : ∃k,j=i+(k+1) := ⟨j-i-1,by omega⟩
  have h := highLow a.1 a.2.2.2
  have g : moment P w i<moment P w (i+(k+1)) :=
    increasing _ _ b
  rw [value,Nat.add_sub_cancel_left,Nat.add_mod,Nat.mul_mod,←power]
  rw [Nat.add_mod,Nat.add_mod (moment P w i),Nat.mul_mod] at h
  omega

end Rule30.TrackTriplet
