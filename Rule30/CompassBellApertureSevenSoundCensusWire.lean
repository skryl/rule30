import Rule30.CompassBellApertureSevenSoundCensusGhost

/-! The slot reader recovers the data from the literal source tape.
Among equal-size distributions the first break date recovers the
entire ordinary word, even though the selector itself is omitted. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open SparseTag (Bits)
open Rotor.Front.Pair.Compass.Queue

def unpack : Nat → Bits → Bits
  | 0,_ => []
  | n+1,w => w[4]?.getD false::unpack n (w.drop 8)
def extract (w : Bits) :=
  let n := (w.length-40)/16
  unpack (n+1) (w.drop (8*(2+n)))
def directCode := Shell.encode (fun w => strip (extract w))

theorem recover (w x : Bits) : unpack w.length (slots w++x)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change unpack (w.length+1) ((slot b++slots w)++x)=_
    rw [List.append_assoc,unpack,show 8=(slot b).length by cases b <;> rfl,
      List.drop_left,ih]
    cases b <;> rfl

theorem extracted (v : Bits) (b : Bool) : extract (raw v b)=b::v := by
  rw [extract,full,show (length v.length-40)/16=v.length by unfold length;omega]
  have h : (requests (side v b)).length=8*(2+v.length) := by
    rw [(widthAt _).2,sideLength]
  rw [raw,←h,List.drop_left,slots,List.flatMap_append,List.append_assoc]
  exact recover (b::v) _

theorem literalCode (v : Bits) (b : Bool) : directCode.row (raw v b)=code.row (b::v) := by
  simp only [directCode,code,Shell.encoded,extracted]

theorem initializedRaw (v : Bits) (b : Bool) :
    sim.Rel (CTS.initial program (raw v b)) (directCode.row (raw v b)) := by
  rw [literalCode];exact initialized v b

theorem rankEqual {u v : Bits} {a b : Bool} (h : entry u a=entry v b) : a::u=b::v := by
  have t : raw u a=raw v b := by
    apply (Fast.comparison 0 _ _).mp
    rw [←show entry u a=Rotor.Front.Pair.Compass.Queue.launch 0 (raw u a) from rfl,
      ←show entry v b=Rotor.Front.Pair.Compass.Queue.launch 0 (raw v b) from rfl,h]
  have e := congrArg extract t
  rwa [extracted,extracted] at e

theorem firstIdentity (v : Bits) :
    firstLoss v+2210*stations v=Shell.date (RelayGate.stage (epoch v.length) (sizeAt v.length)) 0 := by
  have e : 533*stations v+release v=RelayGate.stage (epoch v.length) (sizeAt v.length) := by
    unfold release RelayGate.stage;rw [←Nat.add_assoc,fits]
  have h := Frame.timing e 0
  rw [Nat.add_zero] at h
  exact h

theorem separate {u v : Bits} (a : u.length=v.length)
    (h : time u=time v ∨ firstLoss u=firstLoss v) : u=v := by
  have t : time u=time v := by
    rcases h with h|h
    · exact h
    have b := firstIdentity u
    have c := firstIdentity v
    have d := fits u
    have e := fits v
    rw [a] at b d
    omega
  rw [time,time,a] at t
  have l := Nat.eq_of_mul_eq_mul_left (positive _) t
  have m := appointed u
  have n := appointed v
  rw [a,l] at m
  exact (List.cons.inj (rankEqual (Nat.add_right_cancel (m.trans n.symm)))).2

end Rule30.Watched.Control.Seven.Edge.Sound.Census
