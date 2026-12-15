import Rule30.CompassBellCrestTempoFieldCode

/-! At least one of the actual first three data sites matters
at some test in every three consecutive rounds. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field

def reads (x : Row) (j : Int) := uses x j 2 ∨ uses x j 3 ∨ uses x j 4
def cold (v : Nat) := (0x14001114140011141400111410001114:Nat).testBit v
def last (v : Nat) := (0x4000004040000040400000000000004:Nat).testBit v

def assembled (a b c d e f : Bool) :=
  2*a.toNat+4*b.toNat+8*c.toNat+16*d.toNat+32*e.toNat+64*f.toNat

def address (x : Row) (j : Int) :=
  assembled (x (j+1)) (x (j+2)) (x (j+3)) (x (j+4)) (x (j+5)) (x (j+6))

theorem checkedBits (a b c d e f : Bool) :
    (bTest a b c d e f ∨ cTest a b c d e f ∨ dTest a b c d e f) ↔
      cold (assembled a b c d e f)=false := by
  unfold bTest cTest dTest
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem checkedAddress : ∀i : Fin 128,i.val.testBit 0=false →
    assembled (i.val.testBit 1) (i.val.testBit 2) (i.val.testBit 3)
      (i.val.testBit 4) (i.val.testBit 5) (i.val.testBit 6)=i.val := by decide +kernel

def output (u v : Nat) := (Pace.roll (2^9*(2^7*v+u)+packet) 8)%128

set_option maxHeartbeats 32000000 in
theorem checkedNext : ∀i : Fin 128,cold i.val=true →
    ∀k : Fin 128,cold (output i.val k.val)=true →
      last i.val=false ∧ last (output i.val k.val)=true := by
  decide +kernel

variable {x : Row} {j : Int} {v : Nat}

theorem Run.address (p : Run x j) (g : Strip x j 7 v) (l : v<128) : Field.address x j=v := by
  have e (i : Int) (lo : 0≤i) (hi : i<7) : x (j+i)=v.testBit i.toNat := by
    have h := g i.toNat (by omega)
    rwa [show j+↑i.toNat=j+i by omega] at h
  have h := g 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,p.2] at h
  rw [Field.address,e 1 (by decide) (by decide),e 2 (by decide) (by decide),
    e 3 (by decide) (by decide),e 4 (by decide) (by decide),
    e 5 (by decide) (by decide),e 6 (by decide) (by decide)]
  exact checkedAddress ⟨v,l⟩ h.symm

theorem Run.reads (p : Run x j) : Field.reads x j ↔ cold (Field.address x j)=false := by
  rw [Field.reads,p.uses 2 (by decide),p.uses 3 (by decide),p.uses 4 (by decide)]
  simp only [write,Five.Stock.flip,Int.add_right_inj,↓reduceIte]
  exact checkedBits _ _ _ _ _ _

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
