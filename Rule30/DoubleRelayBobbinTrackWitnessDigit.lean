import Rule30.DoubleRelayBobbinTrackWitnessRing

/-! A measured head high cannot be counterfeited by changing later answers. The cursor permanently stores that decision as a low octal digit of its nominal clock increment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

open Retry.Reader (Cursor stride move payload)
open Retry.Sparse (cursor read)

def digit : Option Bool → Nat
  | none => 7
  | some false => 3
  | some true => 1

theorem stride_eq (j : Nat) (b : Option Bool) :
    stride j b=2^j*digit b := by
  cases b with
  | none => rfl
  | some b => cases b <;> simp [stride,Queue.skip,digit,Nat.pow_succ] <;> omega

theorem high (j e m : Nat) (l : j+3≤e) : ∃u,2^e*m=2^j*(8*u) := by
  obtain ⟨w,h⟩ := Nat.pow_dvd_pow 2 l
  exact ⟨w*m,by rw [h,Nat.pow_add,show (2:Nat)^3=8 by decide];simp only [Nat.mul_assoc]⟩

theorem unit (q : Queue.Panel) (l : Nat → Nat) (j : Nat) (c : Cursor)
    (b : Option Bool) (h : j+3≤c.edge) :
    ∃u,(move q l j c b).nominal=c.nominal+q.P*(2^j*(digit b+8*u)) := by
  let e := if b.isNone then c.edge+3 else c.edge
  obtain ⟨u,v⟩ := high j e (payload l j b) (by unfold e;split <;> omega)
  refine ⟨u,?_⟩
  change c.nominal+q.P*(stride j b+2^e*payload l j b)=_
  rw [stride_eq,v,Nat.mul_add (2^j)]

theorem beyond (q : Queue.Panel) (l : Nat → Nat) (j k : Nat) (c : Cursor)
    (b : Option Bool) (h : j+3≤c.edge) (z : j+3≤k) :
    ∃u,(move q l k c b).nominal=c.nominal+q.P*(2^j*(8*u)) := by
  let e := if b.isNone then c.edge+3 else c.edge
  obtain ⟨u,v⟩ := high j e (payload l k b) (by unfold e;split <;> omega)
  obtain ⟨r,f⟩ := high j k (digit b) z
  refine ⟨r+u,?_⟩
  change c.nominal+q.P*(stride k b+2^e*payload l k b)=_
  rw [stride_eq,v,f,Nat.mul_add 8,Nat.mul_add (2^j)]

variable {p : CTS.Program} {g i m : Nat} {C : Column}
local notation "R" => cursor p g m C
local notation "Q" => Queue.panel p

theorem grows (h : 3*i+3≤(R i).edge) (r : Nat) : 3*i+3≤(R (i+r)).edge := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [←Nat.add_assoc,cursor]
    simp only [move]
    split <;> omega

theorem remembered (h : 3*i+3≤(R i).edge) (r : Nat) :
    ∃u,(R (i+1+r)).nominal=(R i).nominal+
      (Q).P*(2^(3*i)*(digit (read p g m C i)+8*u)) := by
  induction r with
  | zero =>
    rw [Nat.add_zero,cursor]
    exact unit _ _ _ _ _ h
  | succ r ih =>
    obtain ⟨u,v⟩ := ih
    have b := grows h (1+r)
    rw [←Nat.add_assoc] at b
    rw [←Nat.add_assoc,cursor]
    obtain ⟨d,z⟩ := beyond Q (Retry.Reader.register p) (3*i) (3*(i+1+r))
      (R (i+1+r)) (read p g m C (i+1+r)) b (by omega)
    refine ⟨u+d,?_⟩
    change (move _ _ _ _ (read p g m C (i+1+r))).nominal=_
    rw [z,v,Nat.mul_add 8,Nat.add_assoc,←Nat.add_assoc (digit _),
      Nat.mul_add (2^(3*i)) (_+8*u),Nat.mul_add (Q).P]

end Rule30.DoubleRelay.Bobbin.Track.Witness
