import Rule30.SuccinctWestCubeTransport

/-! A product packet whose all-high instance is the unmodified wave.
The three disjoint masks copy individual input literals, with polarity
determined by the bit of the periodic background at that location. -/
namespace Rule30.Succinct.West.Wave.Cube
open Transport
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 4096

def seed (u v e : Bool) : Nat :=
  0x123a ^^^ (0x2b*u.toNat) ^^^ (0x2084*v.toNat) ^^^ (0x8940*e.toNat)

def cycle : Bool → Bool → Bool → Nat
  | false,false,false => 0x1191120011b1122f118e121711af123e1194120611b512291189121211a8123a1191120011b1122f118e121711af123e1194120611b512291189121211a8123a
  | false,false,true => 0x9a739bec9af69b7b9a729bed9af79b7a9a739bec9af69b7b9a729bed9af79b7a9a739bec9af69b7b9a729bed9af79b7a9a739bec9af69b7b9a729bed9af79b7a
  | false,true,false => 0x334f32d73329329c336032fc330032b2334132da33233290336a32f6330b32bd334c32d5332a329e336332fe330332b1334332d833203292336832f4330832be
  | false,true,true => 0xbbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfebbfe
  | true,false,false => 0x11ab12381193120211b2122d118c121511ad123d1197120511b7122a118a121111ab12381193120211b2122d118c121511ad123d1197120511b7122a118a1211
  | true,false,true => 0x9a549bc39acd9b5a9a589bcb9ac79b559a539bc49ac89b5e9a5e9bcd9ac29b509a559bc29acc9b5b9a599bca9ac69b549a529bc59ac99b5f9a5f9bcc9ac39b51
  | true,true,false => 0x336e32f3330c32b9334b32d2332e3299336432f8330632b7334632dd33273296336d32f0330e32bb334932d1332c329a336632fb330432b5334532de33253295
  | true,true,true => 0xbbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5bbd5

def code (u v e : Bool) (j : Nat) := (cycle u v e >>> (16*(j%32))) % 65536

theorem initial : ∀u v e,code u v e 0=seed u v e := by decide +kernel

theorem steps : ∀u v e,Loop 16 25 32 (code u v e) := by
  unfold Loop
  decide +kernel

def change (u v e : Bool) (i : Nat) :=
  if (0x2b:Nat).testBit i then !u
  else if (0x2084:Nat).testBit i then !v
  else if (0x8940:Nat).testBit i then !e
  else false

theorem literals : ∀u v e,∀i : Fin 16,
    (seed u v e).testBit i.val=(pattern 4 12 ↑i.val ^^ change u v e i.val) := by
  decide +kernel

theorem disjoint :
    (0x2b:Nat) &&& 0x2084=0 ∧ (0x2b:Nat) &&& 0x8940=0 ∧
    (0x2084:Nat) &&& 0x8940=0 := by decide

def near (u v e : Bool) := evolve (pulse 16 25 (seed u v e)) 49

theorem early : ∀u v e,∀j : Fin 16,¬∀i : Fin 5,
    (evolve (near u v e) j.val).testBit (16-j.val+i.val)=false := by
  decide +kernel

theorem later : ∀u v e, ∀i : Fin 5,
    (evolve (near u v e) 16).testBit i.val=((u && v && e) && decide (i.val=0)) := by
  decide +kernel

end Rule30.Succinct.West.Wave.Cube
