import Rule30.PentaMirrorRollBoard

/-! A 102-cell clock and a 46-cell connector in the right-moving
frame. The connector changes the effective phase by 10 mod 17.
The entries are verified directly against the local rule. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

open HiddenTile

inductive Kind
  | landing (b : Bool)
  | tile (b : Bool)
  | start | loop | turn | cap
deriving DecidableEq, Repr

open Kind

def width : Kind → Nat
  | .start | .loop => 102
  | .turn => 46
  | _ => 26

def wide (t : Nat) : Nat :=
  match t%17 with
  | 0 => 0x1c6e7884f7b29436bc54bab4d4
  | 1 => 0x1351c6e7884f7b29436bc54bab
  | 2 => 0x2ead351c6e7884f7b29436bc54
  | 3 => 0x3152ead351c6e7884f7b29436b
  | 4 => 0xdaf152ead351c6e7884f7b294
  | 5 => 0xa50daf152ead351c6e7884f7b
  | 6 => 0x3deca50daf152ead351c6e7884
  | 7 => 0x2213deca50daf152ead351c6e7
  | 8 => 0x1b9e213deca50daf152ead351c
  | 9 => 0x1471b9e213deca50daf152ead3
  | 10 => 0x2b4d471b9e213deca50daf152e
  | 11 => 0x14bab4d471b9e213deca50daf1
  | 12 => 0x2bc54bab4d471b9e213deca50d
  | 13 => 0x1436bc54bab4d471b9e213deca
  | 14 => 0x3b29436bc54bab4d471b9e213d
  | 15 => 0x4f7b29436bc54bab4d471b9e2
  | _ => 0x27884f7b29436bc54bab4d471b

def short (t : Nat) : Nat :=
  match t%17 with
  | 0 => 0x1c6e7884f52e
  | 1 => 0x1351c6e78af1
  | 2 => 0x2ead351c6d0d
  | 3 => 0x3152ead352ca
  | 4 => 0xdaf152eaf3d
  | 5 => 0xa50daf150e2
  | 6 => 0x3deca50dac9b
  | 7 => 0x2213deca53f4
  | 8 => 0x1b9e213dee0b
  | 9 => 0x1471b9e2118c
  | 10 => 0x2b4d471b9d6b
  | 11 => 0x14bab4d47294
  | 12 => 0x2bc54bab4f7b
  | 13 => 0x1436bc54b884
  | 14 => 0x3b29436bc6e7
  | 15 => 0x4f7b294351c
  | _ => 0x27884f7b2ad3


def chunk (t : Nat) : Kind → Nat
  | .landing b => clock b t
  | .tile _ => clock false t
  | .start | .loop => wide t
  | .turn => short t
  | .cap => clock true (t+10)

def east (t : Nat) : Kind → Nat
  | .landing _ => clock true t
  | .tile b => clock b t
  | .start => clock false t
  | .loop | .turn => wide t
  | .cap => short t

def padded (t : Nat) (a : Kind) :=
  chunk t a + 2^(width a) * east t a

theorem big (a : Kind) : 26≤width a := by cases a <;> decide +revert

theorem period (t t' : Nat) (a : Kind) (h : t%17=t'%17) :
    chunk t a=chunk t' a ∧ east t a=east t' a := by
  cases a <;> simp only [chunk,east,wide,short,clock,h,show (t+10)%17=(t'+10)%17 by omega,and_self]

set_option maxHeartbeats 2000000 in
theorem table (t : Fin 17) (a : Kind) :
    chunk t.val a < 2^(width a) ∧
    HiddenTile.tick (padded t.val a) % 2^(width a) = chunk (t.val+1) a := by
  cases a with
  | landing b | tile b => cases b <;> decide +revert +kernel
  | _ => decide +revert +kernel

theorem link (t : Nat) (a : Kind) :
    chunk t a < 2^(width a) ∧
    HiddenTile.tick (padded t a) % 2^(width a) = chunk (t+1) a := by
  have e := table ⟨t%17,by omega⟩ a
  have h := period (t%17) t a (by omega)
  simpa only [padded,h.1,h.2,(period (t%17+1) (t+1) a (by omega)).1] using e

end Rule30.Penta.Mirror.Drift
