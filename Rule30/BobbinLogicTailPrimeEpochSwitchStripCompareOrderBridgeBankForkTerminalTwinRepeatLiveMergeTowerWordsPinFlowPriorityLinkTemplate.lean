import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkRead
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminal

/-! Two occupied slots to the east of this receiver. The
next western payload can be arbitrarily far away. Before
its arrival all required reference bits have stabilized
to a four-tick cycle by tick twenty. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
open Carrier (ray Agree)
open Clock (Returns)

def code (b a z : Bool) :=
  (2+b.toNat) ||| ((2+a.toNat) <<< 8) ||| ((2+z.toNat) <<< 16)

def model (b a z : Bool) := tape (code b a z)

def Installed (x : Row) (b a z : Bool) :=
  ∀i : Int,0≤i → i≤17 → x i=model b a z i

def clipped (d : Nat) := min d 5

def packet (b a z c : Bool) (d : Nat) :=
  let w := word (code b a z) (4*d) 19
  ((w >>> 2) <<< 2) ||| c.toNat

theorem high : ∀b a z : Bool,model b a z 17=true := by decide +kernel

theorem cycle (b a z : Bool) : Returns (model b a z) 18 20 4 := by
  have e : word (code b a z) (20+4) 19=word (code b a z) 20 19 := by
    cases b <;> cases a <;> cases z <;> decide +kernel
  exact Fork.returns e

theorem after (b a z : Bool) (d : Nat) :
    Agree 18 (ray (model b a z) (4*d)) (ray (model b a z) (4*clipped d)) := by
  by_cases h : d≤5
  · rw [clipped,Nat.min_eq_left h]
    exact fun _ _ => rfl
  rw [clipped,Nat.min_eq_right (by omega),show 4*d=20+4*(d-5) by omega]
  exact (cycle b a z).times (d-5)

variable {x : Row} {d : Nat} {b a z c : Bool}

theorem through (r : Installed x b a z) :
    Agree 17 (clean x) (model b a z) := by
  intro i l
  rw [clean]
  split
  next g => rw [model,tape,if_pos g]
  exact r i (by omega) l

theorem more (r : Installed x b a z) {t : Nat} (l : 1≤t) :
    Agree 18 (ray (clean x) t) (ray (model b a z) t) := by
  have g : Agree (↑(17:Nat)) (ray (clean x) 0) (ray (model b a z) 0) := by
    intro i e
    simpa [ray,Rule30.run] using through r i e
  have h : ray (model b a z) 0 (↑(17:Nat))=true := by
    simpa [ray,Rule30.run] using high b a z
  exact Terminal.remain (i:=18) (Terminal.reset g h) l

theorem packetPin : ∀b a z c : Bool,∀d : Fin 6,
    let r := tape (packet b a z c d.val)
    r 0=c ∧ r 1=false ∧ ∀i : Fin 17,
      r (↑i.val+2)=(evolve (code b a z) (4*d.val)).testBit (i.val+2) := by decide +kernel

theorem arrival (p : Pair x d b c) (r : Installed x b a z) :
    ∀i : Int,0≤i → i≤18 → ray x (4*d) i=tape (packet b a z c (clipped d)) i := by
  have l := p.pos
  have h := packetPin b a z c ⟨clipped d,by unfold clipped;omega⟩
  intro i v e
  by_cases m : i=0
  · subst i;exact (arrived p).1.trans h.1.symm
  by_cases s : i=1
  · subst i;exact (arrived p).2.1.trans h.2.1.symm
  have f := h.2.2 ⟨i.toNat-2,by omega⟩
  dsimp only at f
  rw [show (↑(i.toNat-2:Nat):Int)+2=i by omega,show i.toNat-2+2=i.toNat by omega] at f
  rw [later p i (by omega),more r (by omega) i e,after _ _ _ _ i e,f]
  exact (show ray (model b a z) (4*clipped d) i=
    ray (model b a z) (4*clipped d) ↑i.toNat by rw [Int.toNat_of_nonneg v]).trans
      (atRay _ _ _)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
