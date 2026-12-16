import Rule30.DoubleRelayBobbinTrackPick
import Rule30.DoubleRelayBobbinTrackAddress

/-! Zero padding on the two sides of a payload supplies extra slots on each
selector lane. Trim just those slots off the lane fragment before packing it. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open scoped List
set_option Elab.async false

def Z (n : Nat) : Word := List.replicate n false

@[simp] theorem Z_length (n : Nat) : (Z n).length=n := List.length_replicate

theorem Z_add (i j : Nat) : Z (i+j)=Z i ++ Z j := by
  induction i with
  | zero => simp [Z]
  | succ i ih =>
    rw [Nat.succ_add]
    unfold Z at *
    rw [List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem Z_prefix {i j : Nat} (h : i≤j) : Z i <+: Z j :=
  ⟨Z (j-i),by rw [←Z_add,Nat.add_sub_of_le h]⟩

theorem Z_suffix {i j : Nat} (h : i≤j) : Z i <:+ Z j :=
  ⟨Z (j-i),by rw [←Z_add,Nat.sub_add_cancel h]⟩

def frame (P : Word) (a L : Nat) : Word := Z a ++ P ++ Z (L-a)

theorem frame_length (P : Word) {a L : Nat} (ha : a≤L) :
    (frame P a L).length=P.length+L := by
  simp only [frame,List.length_append,Z_length]
  omega

theorem frame_left (P : Word) {a L i : Nat} (h : i≤a) :
    Z i <+: frame P a L :=
  (Z_prefix h).trans ((List.prefix_append _ P).trans (List.prefix_append _ _))

theorem frame_right (P : Word) {a L j : Nat} (h : j≤L-a) :
    Z j <:+ frame P a L :=
  (Z_suffix h).trans (List.suffix_append _ _)

def trim (i j n : Nat) (u v : Word) : Word :=
  u.drop i ++ List.replicate (n+i+j-u.length-v.length) true ++ v.take (v.length-j)

theorem trim_length {i j n : Nat} {u v : Word}
    (hu : i≤u.length) (hv : j≤v.length) (hn : u.length+v.length≤n) :
    (trim i j n u v).length=n := by
  simp only [trim,List.length_append,List.length_drop,List.length_replicate,List.length_take]
  omega

theorem trim_restore (n : Nat) {i j : Nat} {u v : Word}
    (hu : Z i <+: u) (hv : Z j <:+ v) :
    Z i ++ trim i j n u v ++ Z j =
      u ++ List.replicate (n+i+j-u.length-v.length) true ++ v := by
  obtain ⟨p,rfl⟩ := hu
  obtain ⟨s,rfl⟩ := hv
  have e : (Z i ++ p).drop i=p := by
    simpa only [Z_length] using (List.drop_left (l₁:=Z i) (l₂:=p))
  simp only [trim,e,List.length_append,Z_length,Nat.add_sub_cancel,List.take_left,List.append_assoc]

theorem pick_frame (l : Lane) {B : Nat} (P : Word) (a L : Nat) (hB : 2≤B)
    (hd : l.stride B ∣ P.length) :
    pick (l.stride B) (l.offset B) (frame P a L) =
      Z ((a+l.stride B-1-l.offset B)/l.stride B) ++ pick (l.stride B) (l.addr B a) P ++
      Z ((L-a+l.stride B-1-l.addr B a)/l.stride B) := by
  have h := l.positive hB
  rw [frame,List.append_assoc,pick_append h (l.bound hB),Z_length]
  change pick _ _ _ ++ pick (l.stride B) (l.addr B a) (P ++ Z (L-a)) = _
  rw [pick_append h (l.addr_lt hB a),Nat.mod_eq_zero_of_dvd hd,Nat.sub_zero,
    Nat.add_mod_right,Nat.mod_eq_of_lt (l.addr_lt hB a),List.append_assoc]
  simp only [Z,pick_replicate]

end Rule30.DoubleRelay.Bobbin.Track
