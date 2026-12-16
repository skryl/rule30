import Rule30.PentaTollSwiftBootMap

/-! The six-cell search domain and the consequence of its raw
table. A mask uses bit 0 for cell 221, through bit 5 for 226. The
negative conclusion concerns only the six-slot reset program. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def mask (m : Nat) := [m.testBit 0,m.testBit 1,m.testBit 2,m.testBit 3,m.testBit 4,m.testBit 5]
def code (a b c d e f : Bool) :=
  a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat
def survivors : List Nat := [15,23,31,32,33,47,55,56]
def Scan :=
  (∀m,m<64 → (run (trial 1 false (mask m)) 834444 220=false ↔ m∈survivors)) ∧
  ∀m,m∈survivors → run (trial 2 false (mask m)) 1668888 220=true

theorem covers : ∀a b c d e f : Bool,
    code a b c d e f<64 ∧ mask (code a b c d e f)=[a,b,c,d,e,f] := by decide +kernel

theorem one (s : Scan) (m : Nat) (l : m<64) :
    seen (rig.row (false::mask m)) 1=false ↔ m∈survivors := by
  rw [installed,finite 1 false _ _ (by decide)]
  exact s.1 m l

theorem two (s : Scan) (m : Nat) (l : m<64) :
    seen (rig.row (false::mask m)) 1=true ∨ seen (rig.row (false::mask m)) 2=true := by
  by_cases e : seen (rig.row (false::mask m)) 1=false
  · right
    rw [installed,finite 2 false _ _ (by decide)]
    exact s.2 m ((one s m l).mp e)
  left
  cases p : seen (rig.row (false::mask m)) 1
  · exact (e p).elim
  rfl

theorem reject (s : Scan) (a b c d e f : Bool) (k : Nat) (l : 2≤k) :
    ¬Copies [a,b,c,d,e,f] k := by
  intro h
  have u := (copy_iff _ _).mp h false
  obtain ⟨r,q⟩ := covers a b c d e f
  have t := two s _ r
  rw [q,u _ (by omega),u _ (by omega)] at t
  simp at t

end Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
