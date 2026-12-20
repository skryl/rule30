import Rule30.LampStopQuintTwinRun

/-!
Three cards decode any of the sixteen Boolean functions of the two
stored bits. With the preceding four cards this makes a 70-tick
instruction. The input and output are both in the one-bit branch
format. Complementary tables share their first two register words.
-/
namespace Rule30.LampStop.Quint.Twin
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 240000000

abbrev Table := Fin 16
def output (t : Table) (b o : Bool) := t.val.testBit (2*b.toNat+o.toNat)

def idx (t : Table) := min t.val (15-t.val)

def alpha (t : Table) : Bool → Bool → Word :=
  match idx t with
  | 0 | 3 | 4 | 7 => four ⟨0x3e94,0x3eccc⟩ ⟨0x2c94,0x30ccc⟩ ⟨0x0694,0x3eccc⟩ ⟨0x3894,0xccccc⟩
  | 1 => four ⟨0x06b4,0xb8ecc⟩ ⟨0x18b4,0xeeecc⟩ ⟨0x3bb4,0xccecc⟩ ⟨0x0bb4,0xccecc⟩
  | 2 | 5 => four ⟨0x2fcf,0xccee3⟩ ⟨0x3dcf,0xccee3⟩ ⟨0x1bcf,0xeeee3⟩ ⟨0x29cf,0xf8ee3⟩
  | _ => four ⟨0x3435,0xc3bbb⟩ ⟨0x2035,0xbbbbb⟩ ⟨0x0835,0xfbbbb⟩ ⟨0x3435,0xc3bbb⟩

def beta (t : Table) : Bool → Bool → Word :=
  match idx t with
  | 0 => four ⟨0x1a20,0xeeee0⟩ ⟨0x1a20,0xeeee0⟩ ⟨0x1a20,0xeeee0⟩ ⟨0x3a20,0xeeee0⟩
  | 1 => four ⟨0x0f27,0xb33b3⟩ ⟨0x2527,0xefbb3⟩ ⟨0x3327,0xefbb3⟩ ⟨0x3327,0xefbb3⟩
  | 2 => four ⟨0x3ef7,0xfb3e3⟩ ⟨0x3ef7,0xfb3e3⟩ ⟨0x2cf7,0xe3be3⟩ ⟨0x06f7,0xfb3e3⟩
  | 3 => four ⟨0x0890,0xefbb0⟩ ⟨0x0690,0xb33b0⟩ ⟨0x0890,0xefbb0⟩ ⟨0x2a90,0xb33b0⟩
  | 4 => four ⟨0x0690,0xb33b0⟩ ⟨0x0890,0xefbb0⟩ ⟨0x0690,0xb33b0⟩ ⟨0x2090,0xb33b0⟩
  | 5 => four ⟨0x0f27,0xb33b3⟩ ⟨0x0f27,0xb33b3⟩ ⟨0x1527,0xefbb3⟩ ⟨0x3327,0xefbb3⟩
  | 6 => four ⟨0x0cf2,0xf8f8e⟩ ⟨0x06f2,0xe3f8e⟩ ⟨0x06f2,0xe3f8e⟩ ⟨0x0cf2,0xf8f8e⟩
  | _ => four ⟨0x13fe,0xf8ffe⟩ ⟨0x13fe,0xf8ffe⟩ ⟨0x13fe,0xf8ffe⟩ ⟨0x37fe,0xe3ffe⟩

theorem alpha_valid (t : Table) (b o : Bool) : Good (alpha t b o) := by
  apply Verify.valid
  revert t b o
  decide +kernel

theorem beta_valid (t : Table) (b o : Bool) : Good (beta t b o) := by
  apply Verify.valid
  revert t b o
  decide +kernel

theorem entry_link (t : Table) (b o : Bool) :
    Link (initial (state false false)) (initial (state b o))
      (alpha t false false) (alpha t b o) := by
  apply Bridge.link
  revert t b o
  decide +kernel

theorem alpha_link (t : Table) (b o : Bool) :
    Link (alpha t false false) (alpha t b o) (beta t false false) (beta t b o) := by
  apply Bridge.link
  revert t b o
  decide +kernel

theorem beta_link (t : Table) (b o : Bool) :
    Link (beta t false false) (beta t b o)
      (initial (branch (output t false false))) (initial (branch (output t b o))) := by
  apply Bridge.link
  revert t b o
  decide +kernel

end Rule30.LampStop.Quint.Twin
