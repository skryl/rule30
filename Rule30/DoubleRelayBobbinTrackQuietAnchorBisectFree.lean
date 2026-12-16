import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectDistinct

/-! A shorter label bound. Each of the selected 2^r independent
labels still supports all four control pairs on one appointment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square (stride power base curve vector gate labels surcharge packet Gate weight copies corner)
open Four (source)
open TrackReturn (bisect finds)
open Rotor.Front.Pair.Compass.Queue.Station (armed probe due guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false

def room (r : Nat) := 8+(r+2*(r+4).log2)

private theorem scale {j : Nat} (h : 2≤j) : j+2≤2^j := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e|e
    · rw [←e];decide
    have := ih (by omega)
    rw [Nat.pow_succ];omega

theorem enough (r : Nat) : 2^r≤(packets (room r)).length := by
  let j := (r+4).log2
  have a : j+2≤2^j := scale ((Nat.le_log2 (by omega)).mpr (by omega))
  have b : r+4<2^j*2 := by rw [←Nat.pow_succ];exact Nat.lt_log2_self
  have p : room r+1≤4*2^j := by change 8+(r+2*j)+1≤_;omega
  have u := (capacity (room r)).2.2.2
  have t : room r+1=9+(j+j)+r := by change 8+(r+2*j)+1=_;omega
  rw [t,Nat.pow_add 2 _ r,Nat.pow_add 2 9,Nat.pow_add,←t] at u
  have g := Nat.mul_le_mul_right (packets (room r)).length (Nat.mul_le_mul_left 32
    (Nat.mul_le_mul p p))
  rw [Nat.mul_assoc,Nat.mul_assoc] at g
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans u (Nat.le_trans g (Nat.le_of_eq ?_)))
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
  rw [show 2^9=32*(4*4) by decide]
  ac_rfl

def select (r : Nat) (i : Fin (2^r)) :=
  (packets (room r))[i.val]'(Nat.lt_of_lt_of_le i.isLt (enough r))

theorem includes (r : Nat) (i : Fin (2^r)) : select r i∈packets (room r) :=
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
    let t := tick (room r)
    let k := k (room r)
    let d := result (room r) x y
    u.length=56*(r+2*(r+4).log2+10) ∧
    Station.horizon source u 1=k ∧
    run (wire r i x y) t (site (room r))=d ∧
    Report (wire r i x y) (due t) (!d) ∧
    (Watched.alarm.eventually (wire r i x y) ↔ Halts CTS.next CTS.halted (CTS.initial source u)) ∧
    (Watched.alarm.eventually (wire r i x y) ↔ d=false) := by
  have l := includes r i
  refine ⟨?_,rank l x y,?_,?_,correct l x y,?_⟩
  · rw [widthAt l x y,room];omega
  · rw [wire,prepared];exact sample l x y
  · rw [wire,prepared];exact report l x y
  rw [wire,prepared];exact alarm l x y

def control (r : Nat) (i : Fin (2^r)) (a b : Bool) :=
  wire r i (a ^^ (settings (room r)).a) (b ^^ (settings (room r)).b)

theorem independent (r : Nat) (i : Fin (2^r)) (a b : Bool) :
    Watched.alarm.eventually (control r i a b) ↔ a=false ∧ b=false := by
  unfold control
  rw [(all r i _ _).2.2.2.2.2]
  simp [result,corner]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
