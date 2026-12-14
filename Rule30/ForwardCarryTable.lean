import Rule30.ForwardReach

/-!
An incoming wave with a zero at the marker. The primary pair starts
at the very first free ray. With the active command the relay now
preserves both the written site and its partner.
-/
namespace Rule30.ForwardCarry
open ForwardReach

structure Schedule where
  write : Nat
  use : Nat
  swap : Bool
  deriving DecidableEq, Repr

def schedule (p : Fin 32) : Schedule :=
  match p.val with
  | 0 => ⟨209,555,false⟩
  | 1 => ⟨377,703,true⟩
  | 2 => ⟨195,827,true⟩
  | 3 => ⟨549,897,true⟩
  | 4 => ⟨155,471,false⟩
  | 5 => ⟨457,1329,false⟩
  | 6 => ⟨144,702,false⟩
  | 7 => ⟨968,1040,false⟩
  | 8 => ⟨217,315,true⟩
  | 9 => ⟨40,794,false⟩
  | 10 => ⟨277,339,true⟩
  | 11 => ⟨159,367,true⟩
  | 12 => ⟨155,229,false⟩
  | 13 => ⟨811,1077,false⟩
  | 14 => ⟨251,397,false⟩
  | 15 => ⟨225,459,true⟩
  | 16 => ⟨61,409,false⟩
  | 17 => ⟨259,455,true⟩
  | 18 => ⟨1279,1675,false⟩
  | 19 => ⟨480,712,false⟩
  | 20 => ⟨943,1363,false⟩
  | 21 => ⟨26,698,false⟩
  | 22 => ⟨566,1292,false⟩
  | 23 => ⟨675,753,true⟩
  | 24 => ⟨218,244,false⟩
  | 25 => ⟨292,1112,false⟩
  | 26 => ⟨110,590,true⟩
  | 27 => ⟨598,760,true⟩
  | 28 => ⟨359,439,false⟩
  | 29 => ⟨26,380,true⟩
  | 30 => ⟨857,1257,false⟩
  | _ => ⟨869,1105,true⟩

def primary (v : Cells) : Pair := ⟨v.a,v.b⟩

def Schedule.secondary (s : Schedule) (v : Cells) : Pair :=
  if s.swap then ⟨v.d,v.c⟩ else ⟨v.c,v.d⟩

def Schedule.act (s : Schedule) (v : Cells) : Cells :=
  ⟨v.a,v.b,v.c ^^ (v.a ^^ s.swap),v.d ^^ !(v.a ^^ s.swap)⟩

theorem Schedule.act_primary (s : Schedule) (v : Cells) : primary (s.act v)=primary v := rfl

theorem Schedule.act_secondary (s : Schedule) (v : Cells) :
    s.secondary (s.act v)=(s.secondary v).toggle v.a := by
  unfold secondary act
  cases s.swap <;> simp [Pair.toggle]

def driver (p : Fin 32) (q : Bool) :=
  wave (delay q+p.val%16) <<< (2-p.val/16)

def middle (p : Fin 32) := evolve (driver p true) (schedule p).write

def put (p : Fin 32) (q : Bool) (j : Fin 16) :=
  primary (sample (driver p q) j (schedule p).write)

def follow (p : Fin 32) (j : Fin 16) :=
  sample (middle p) j ((schedule p).use-(schedule p).write)

def Good (p : Fin 32) :=
  0<(schedule p).write ∧ (schedule p).write<(schedule p).use ∧
  (schedule p).use≤1675 ∧ ∀ j : Fin 16,
    (∀ q, put p q j=(primary (bits j.val)).toggle q) ∧
    follow p j=(schedule p).act (bits j.val)

set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

private theorem entry0 : Good 0 := by unfold Good; decide +kernel
private theorem entry1 : Good 1 := by unfold Good; decide +kernel
private theorem entry2 : Good 2 := by unfold Good; decide +kernel
private theorem entry3 : Good 3 := by unfold Good; decide +kernel
private theorem entry4 : Good 4 := by unfold Good; decide +kernel
private theorem entry5 : Good 5 := by unfold Good; decide +kernel
private theorem entry6 : Good 6 := by unfold Good; decide +kernel
private theorem entry7 : Good 7 := by unfold Good; decide +kernel
private theorem entry8 : Good 8 := by unfold Good; decide +kernel
private theorem entry9 : Good 9 := by unfold Good; decide +kernel
private theorem entry10 : Good 10 := by unfold Good; decide +kernel
private theorem entry11 : Good 11 := by unfold Good; decide +kernel
private theorem entry12 : Good 12 := by unfold Good; decide +kernel
private theorem entry13 : Good 13 := by unfold Good; decide +kernel
private theorem entry14 : Good 14 := by unfold Good; decide +kernel
private theorem entry15 : Good 15 := by unfold Good; decide +kernel
private theorem entry16 : Good 16 := by unfold Good; decide +kernel
private theorem entry17 : Good 17 := by unfold Good; decide +kernel
private theorem entry18 : Good 18 := by unfold Good; decide +kernel
private theorem entry19 : Good 19 := by unfold Good; decide +kernel
private theorem entry20 : Good 20 := by unfold Good; decide +kernel
private theorem entry21 : Good 21 := by unfold Good; decide +kernel
private theorem entry22 : Good 22 := by unfold Good; decide +kernel
private theorem entry23 : Good 23 := by unfold Good; decide +kernel
private theorem entry24 : Good 24 := by unfold Good; decide +kernel
private theorem entry25 : Good 25 := by unfold Good; decide +kernel
private theorem entry26 : Good 26 := by unfold Good; decide +kernel
private theorem entry27 : Good 27 := by unfold Good; decide +kernel
private theorem entry28 : Good 28 := by unfold Good; decide +kernel
private theorem entry29 : Good 29 := by unfold Good; decide +kernel
private theorem entry30 : Good 30 := by unfold Good; decide +kernel
private theorem entry31 : Good 31 := by unfold Good; decide +kernel

theorem verified (p : Fin 32) : Good p := by
  match p with
  | ⟨0,_⟩ => exact entry0
  | ⟨1,_⟩ => exact entry1
  | ⟨2,_⟩ => exact entry2
  | ⟨3,_⟩ => exact entry3
  | ⟨4,_⟩ => exact entry4
  | ⟨5,_⟩ => exact entry5
  | ⟨6,_⟩ => exact entry6
  | ⟨7,_⟩ => exact entry7
  | ⟨8,_⟩ => exact entry8
  | ⟨9,_⟩ => exact entry9
  | ⟨10,_⟩ => exact entry10
  | ⟨11,_⟩ => exact entry11
  | ⟨12,_⟩ => exact entry12
  | ⟨13,_⟩ => exact entry13
  | ⟨14,_⟩ => exact entry14
  | ⟨15,_⟩ => exact entry15
  | ⟨16,_⟩ => exact entry16
  | ⟨17,_⟩ => exact entry17
  | ⟨18,_⟩ => exact entry18
  | ⟨19,_⟩ => exact entry19
  | ⟨20,_⟩ => exact entry20
  | ⟨21,_⟩ => exact entry21
  | ⟨22,_⟩ => exact entry22
  | ⟨23,_⟩ => exact entry23
  | ⟨24,_⟩ => exact entry24
  | ⟨25,_⟩ => exact entry25
  | ⟨26,_⟩ => exact entry26
  | ⟨27,_⟩ => exact entry27
  | ⟨28,_⟩ => exact entry28
  | ⟨29,_⟩ => exact entry29
  | ⟨30,_⟩ => exact entry30
  | ⟨31,_⟩ => exact entry31

  | ⟨n+32,_⟩ => omega

end Rule30.ForwardCarry
