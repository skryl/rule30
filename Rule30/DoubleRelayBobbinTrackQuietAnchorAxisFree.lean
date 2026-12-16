import Rule30.DoubleRelayBobbinTrackQuietAnchorAxisGenerated

/-! r completely free label bits paired with a separate control
bit. The block count is r plus logarithmic overhead. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
open Rotor.Front.Pair.Compass.Queue.Station (armed start probe due neutral guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false


def room (r : Nat) := r+(r+1).log2+5

private theorem bound (r m : Nat) (e : 2^(room r+1)≤8*((room r+1)*m)) : 2^r≤m := by
  have l : (r+1).log2<r+1 := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  have h : r+1<2^((r+1).log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at h
  have m : 8*(room r+1)≤2^((r+1).log2+6) := by
    rw [room,Nat.pow_add]
    have := Nat.two_pow_pos ((r+1).log2)
    omega
  have y : 2^(room r+1)=2^((r+1).log2+6)*2^r := by
    rw [←Nat.pow_add,show room r+1=(r+1).log2+6+r by unfold room;omega]
  rw [y,←Nat.mul_assoc] at e
  have z := Nat.le_trans (Nat.mul_le_mul_right (2^r) m) e
  exact Nat.le_of_mul_le_mul_left z (by omega)

theorem enough (r : Nat) : 2^r≤(family (room r)).length :=
  bound r _ (capacity (room r)).2.2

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

def wire (r : Nat) (i : Fin (2^r)) (b : Bool) :=
  (code (room r)).row (input (room r) (select r i) b)

theorem fresh {r : Nat} {i j : Fin (2^r)} {b c : Bool}
    (e : wire r i b=wire r j c) : i=j ∧ b=c := by
  rw [wire,wire,prepared,prepared] at e
  obtain ⟨h,t⟩ := recover (includes r i) b (includes r j) e
  exact ⟨one h,t⟩

theorem all (r : Nat) (i : Fin (2^r)) (b : Bool) :
    let u := input (room r) (select r i) b
    let t := contact (room r)
    let k := span (room r)
    u.length=56*(r+(r+1).log2+6) ∧
    Station.horizon source u 1=k ∧
    run (wire r i b) t (site (room r))=b ∧
    Report (wire r i b) (due t) (!b) ∧
    (Watched.alarm.eventually (wire r i b) ↔ Halts CTS.next CTS.halted (CTS.initial source u)) ∧
    (Watched.alarm.eventually (wire r i b) ↔ b=false) := by
  have l := includes r i
  refine ⟨widthAt l b,indexAt l b,?_,?_,correct l b,?_⟩
  · rw [wire,prepared];exact sample l b
  · rw [wire,prepared];exact report l b
  rw [wire,prepared];exact alarm l b

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
