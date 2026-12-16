import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareGenerated

/-! All r-bit labels have all four control settings. Common
width, aperture, appointment and fixed-detector deadline. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
open Rotor.Front.Pair.Compass.Queue.Station (armed start probe due neutral guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false


def room (r : Nat) := 12+(r+2*(r+1).log2)

private theorem bound (r m : Nat)
    (e : 2^(room r+1)≤32*((room r+1)*((room r+1)*m))) : 2^r≤m := by
  have l : (r+1).log2<r+1 := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  have h : r+1<2^((r+1).log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at h
  let a := 2^((r+1).log2)
  have s : room r+1≤16*a := by
    have t : 0<a := Nat.two_pow_pos _
    unfold room a at *
    omega
  let k := 32*((room r+1)*(room r+1))
  have j : k≤8192*(a*a) := by
    have z := Nat.mul_le_mul_left 32 (Nat.mul_le_mul s s)
    unfold k
    refine Nat.le_trans z (Nat.le_of_eq ?_)
    rw [show 8192=32*(16*16) by decide]
    ac_rfl
  have y : 2^(room r+1)=8192*(a*a)*2^r := by
    rw [show room r+1=(13+((r+1).log2+(r+1).log2))+r by unfold room;omega,
      Nat.pow_add 2 _ r,Nat.pow_add 2 13,Nat.pow_add]
  have u : (8192*(a*a))*2^r≤k*m := by
    rw [←y]
    exact Nat.le_trans e (Nat.le_of_eq (by unfold k;ac_rfl))
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ j) u)
    (by unfold k;exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))

theorem enough (r : Nat) : 2^r≤(family (room r)).length :=
  bound r _ (capacity (room r)).2.2.2

def select (r : Nat) (i : Fin (2^r)) :=
  (family (room r))[i.val]'(Nat.lt_of_lt_of_le i.isLt (enough r))

theorem includes (r : Nat) (i : Fin (2^r)) : select r i∈family (room r) :=
  List.getElem_mem _

theorem one {r : Nat} {i j : Fin (2^r)} (e : select r i=select r j) : i=j := by
  have k := List.pairwise_iff_getElem.mp (nodup (room r))
  have l := Nat.lt_of_lt_of_le i.isLt (enough r)
  have u := Nat.lt_of_lt_of_le j.isLt (enough r)
  rcases Nat.lt_trichotomy i.val j.val with v|v|v
  · exact False.elim (k _ _ l u v e)
  · exact Fin.ext v
  exact False.elim (k _ _ u l v e.symm)

def wire (r : Nat) (i : Fin (2^r)) (x y : Bool) :=
  (code (room r)).row (input (room r) (select r i) x y)

theorem fresh {r : Nat} {i j : Fin (2^r)} {x y b c : Bool}
    (e : wire r i x y=wire r j b c) : i=j ∧ x=b ∧ y=c := by
  rw [wire,wire,prepared,prepared] at e
  obtain ⟨h,t⟩ := recover (includes r i) x y (includes r j) e
  exact ⟨one h,t⟩

theorem all (r : Nat) (i : Fin (2^r)) (x y : Bool) :
    let u := input (room r) (select r i) x y
    let t := contact (room r)
    let k := span (room r)
    let d := codeBit (room r) x y
    u.length=56*(r+2*(r+1).log2+14) ∧
    Station.horizon source u 1=k ∧
    run (wire r i x y) t (site (room r))=d ∧
    Report (wire r i x y) (due t) (!d) ∧
    (Watched.alarm.eventually (wire r i x y) ↔ Halts CTS.next CTS.halted (CTS.initial source u)) ∧
    (Watched.alarm.eventually (wire r i x y) ↔ d=false) := by
  have l := includes r i
  refine ⟨?_,indexAt l x y,?_,?_,correct l x y,?_⟩
  · rw [widthAt l x y,room];omega
  · rw [wire,prepared];exact sample l x y
  · rw [wire,prepared];exact report l x y
  rw [wire,prepared];exact alarm l x y

def control (r : Nat) (i : Fin (2^r)) (a b : Bool) :=
  wire r i (a ^^ (which (room r)).a) (b ^^ (which (room r)).b)

theorem independent (r : Nat) (i : Fin (2^r)) (a b : Bool) :
    Watched.alarm.eventually (control r i a b) ↔ a=false ∧ b=false := by
  unfold control
  rw [(all r i _ _).2.2.2.2.2]
  simp [codeBit,corner]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
