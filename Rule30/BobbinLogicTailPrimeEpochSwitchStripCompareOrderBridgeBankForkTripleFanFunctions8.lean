import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanCatalog

/-! Each of the eight fixed preparations has a different phase
in the same verified 32-tick pattern. Reindexing the checked
truth words works at every subsequent departure time. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (ray)
open Plan.Packed (pack)

def phase (a b z : Bool) := a.toNat+2*(!b).toNat+4*z.toNat

theorem same (a b z : Bool) :
    Packed.encode a b z=ray base (4*phase a b z) := by
  cases a <;> cases b <;> cases z <;>
    simp only [Packed.encode,Packed.row,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,
      if_false,layout,Phase.Arc.rows,Phase.Arc.delay,←Carrier.add] <;> rfl

def locate (b : Bool) (t : Nat) (f : Nat → Bool) :=
  shift b (t%4) (pack (fun i => f ((8+i-(t/4)%8)%8)) 8)

def emitter (b : Bool) (d : Nat) := 87866+(point b+2*d)

theorem launch (b : Bool) (t : Nat) (l : settled≤t) (f : Nat → Bool) :
    let d := locate b t f
    d<2127 ∧ ∀i : Nat,i<8 → Trio.bit (ray base (4*i)) (emitter b d) (t+d)=f i := by
  obtain ⟨p,g⟩ := schedule b (t%4) (by omega) (fun i => f ((8+i-(t/4)%8)%8))
  let d := locate b t f
  have a : d<2127 := p
  have j : point b+2*d≤size := by unfold size;cases b <;> simp [point] <;> omega
  refine ⟨a,?_⟩
  intro i k
  have e := g ((t/4+i)%8) (by omega)
  rw [show (8+(t/4+i)%8-(t/4)%8)%8=i by omega] at e
  change state (t%4+d+4*((t/4+i)%8)) (point b+2*d)=f i at e
  have h := physical _ j (4*i+(t+d)) (by unfold settled at l;omega)
  rw [state] at h e
  rw [show (4*i+(t+d))%32=(t%4+d+4*((t/4+i)%8))%32 by omega] at h
  rw [Trio.bit,←Carrier.add,emitter,Int.natCast_add]
  exact h.trans e

def labels (f : Bool → Bool → Bool → Bool) (i : Nat) :=
  f (i.testBit 0) (!(i.testBit 1)) (i.testBit 2)

theorem decode (a b z : Bool) : phase a b z<8 ∧
    (phase a b z).testBit 0=a ∧ (!(phase a b z).testBit 1)=b ∧
    (phase a b z).testBit 2=z := by
  cases a <;> cases b <;> cases z <;> decide +kernel

theorem functions (b : Bool) (t : Nat) (l : settled≤t) (f : Bool → Bool → Bool → Bool) :
    let d := locate b t (labels f)
    d<2127 ∧ ∀r s z : Bool,Trio.bit (Packed.encode r s z) (emitter b d) (t+d)=f r s z := by
  obtain ⟨p,g⟩ := launch b t l (labels f)
  refine ⟨p,?_⟩
  intro r s z
  obtain ⟨a,h,k,v⟩ := decode r s z
  rw [same,g _ a,labels,h,k,v]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
