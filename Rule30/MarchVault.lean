import Rule30.MovingReelMarchDriveRun

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

/-! Load two literal neighboring bits in one 26-tick transfer.
The next field can retain both, or apply a binary gate and
restore a canonical reusable one-bit record. -/

def loader : Command := ⟨0x3563e54,0x287,0x800023⟩
def retain : Command := ⟨0x3563e54,0x87,0x800023⟩

def pins (x y : Bool) := 0x3a3+8*x.toNat+16*y.toNat

def record : Bool → Bool → Nat
  | false,false => 0x17d2
  | true,false => 0x12d2
  | false,true => 0x18f7
  | true,true => 0x084a

def stored (b : Bool) := record (!b) false

def eval (f : Fin 16) (x y : Bool) := f.val.testBit (x.toNat+2*y.toNat)

def gate (f : Fin 16) : Command :=
  match f.val with
  | 0 => ⟨0x3577e14,0x185,0x8081c3⟩
  | 1 => ⟨0x3543e94,0xaa6,0x838002⟩
  | 2 => ⟨0x3573b54,0x88a,0x800402⟩
  | 3 => ⟨0x3543e74,0x696,0x838102⟩
  | 4 => ⟨0x356b654,0x4b7,0x800923⟩
  | 5 => ⟨0x352ae54,0x180f,0x804123⟩
  | 6 => ⟨0x354365c,0x18b7,0x83c103⟩
  | 7 => ⟨0x352ae54,0x37,0x804123⟩
  | 8 => ⟨0x352ae54,0x10a7,0x804023⟩
  | 9 => ⟨0x356ea4c,0x97,0x800033⟩
  | 10 => ⟨0x3542a5c,0xa8f,0x83c103⟩
  | 11 => ⟨0x3573e5c,0x1a86,0x808002⟩
  | 12 => ⟨0x3543a74,0x148f,0x838183⟩
  | 13 => ⟨0x3563e5c,0xfa6,0x898002⟩
  | 14 => ⟨0x357fe50,0x15,0x80010f⟩
  | _ => ⟨0x3567e50,0x89f,0x81010f⟩

theorem load : ∀x y, Good loader (pins x y) (record x y) := by decide +kernel

theorem hold : ∀x y, Good retain (record x y) (record x y) := by decide +kernel

theorem measured : ∀b,(stored b).testBit 8=b := by decide +kernel

theorem unique : ∀x y u v, record x y=record u v → x=u ∧ y=v := by decide +kernel

end Rule30.MovingReel.March.Vault
