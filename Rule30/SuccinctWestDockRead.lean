import Rule30.SuccinctWestDockLoop
import Rule30.SuccinctWestDockQuiet

/-! The moving result reaches a stationary detector. All earlier
ticks are quiet. At the decision tick, site zero contains the AND
and the five-cell zero detector reports its negation. -/
namespace Rule30.Succinct.West.Wave.Dock
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 8192
attribute [local irreducible] Rule30.run

def near (u v : Bool) := evolve (pulse (seed u v)) 1424

theorem early : ∀u v,∀j : Fin 20,¬∀i : Fin 5,
    (evolve (near u v) j.val).testBit (20-j.val+i.val)=false := by
  decide +kernel

theorem later : ∀u v,
    (evolve (near u v) 20).testBit 0=(u && v) ∧
    ((∀i : Fin 5,(evolve (near u v) 20).testBit i.val=false) ↔ (u && v)=false) := by
  decide +kernel

theorem evolve_add (a t k : Nat) : evolve a (t+k)=evolve (evolve a t) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,evolve,ih,evolve]

variable {u v : Bool} {x : Row}

theorem last (h : View x (-1444) (seed u v)) (j i : Nat) (l : j≤20) (z : i<5) :
    run x (1424+j) ↑i=(evolve (near u v) j).testBit (20-j+i) := by
  rw [near,←evolve_add,←probe h _ _ (by omega)]
  congr 1
  omega

theorem approach (h : View x (-1444) (seed u v)) (t : Nat) (l : t<1444) :
    ¬alarm.fires (run x t) := by
  by_cases d : t<1424
  · apply prior 1427
    intro i a
    have p := h.2 (i+1424).toNat
    rw [show -1444+20+↑(i+1424).toNat=i by omega] at p
    rw [p,Packet.supply,pattern,pattern,show 3+↑(i+1424).toNat=1427+i by omega]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  rw [fires]
  intro e
  apply early u v ⟨j,by omega⟩
  intro i
  exact (last h j i.val (by omega) i.isLt).symm.trans (e i.val i.isLt)

theorem read (h : View x (-1444) (seed u v)) :
    run x 1444 0=(u && v) ∧ (alarm.fires (run x 1444) ↔ (u && v)=false) := by
  have a (i : Nat) (l : i<5) :
      run x 1444 ↑i=(evolve (near u v) 20).testBit i := by
    simpa only [Nat.sub_self,Nat.zero_add] using last h 20 i (by decide) l
  refine ⟨(a 0 (by decide)).trans (later u v).1,?_⟩
  rw [fires,←(later u v).2]
  exact ⟨fun f i => (a _ i.isLt).symm.trans (f _ i.isLt),
    fun f i l => (a i l).trans (f ⟨i,l⟩)⟩

end Rule30.Succinct.West.Wave.Dock
