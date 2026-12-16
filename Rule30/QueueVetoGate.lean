import Rule30.MovingLinkStage
import Rule30.CanalAncestryEightSharp

/-! One bit in a nine-cell strip selects a first contact eight
ticks later or permanent silence, with the entire suffix free. -/
namespace Rule30.QueueVeto.Gate
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink Ancestry
variable {x : Row} {b : Int} {p t z : Nat}

theorem read (x : Row) (j : Int) (m : Nat) : ∃ z<2^m, Has x j m z := by
  refine ⟨pack (fun i => x (j+↑i)) m,pack_lt _ _,?_⟩
  intro i hi
  rw [pack_bit]
  simp [hi]

def on (_ v : Nat) := v.testBit 0

theorem fire (h : Loaded x b 9 0x7a) : First x b 8 := by
  have u : inspect on 8 3 0x7a=true := by decide +kernel
  obtain ⟨a,y,k,r⟩ := inspected u b
  have f := h.clean (by decide) a
  refine ⟨⟨f.2.current,?_⟩,fun j l => (f.1 j l).2⟩
  rw [h.replay _ _ (by omega),r,top]
  exact k

theorem stop (h : Loaded x b 9 0x6a) :
    trace x b 3 2 ∧ Locked (run x 2) b 5 := by
  have e : ∀ i : Fin 16, inspect sleeps 2 3 (join 1 9 0x6a i.val)=true := by decide +kernel
  obtain ⟨z,r,w⟩ := read x (b+1+↑(9:Nat)) 4
  have u : Loaded x b 13 (join 1 9 0x6a z) := ⟨h.1,h.2.append w⟩
  exact u.rest (by decide) (e ⟨z,r⟩)

theorem silent (h : Loaded x b 9 0x6a) : Off x b :=
  (stop h).1.off (stop h).2.forever

theorem lowSharp (b : Int) : Loaded (lay b 3 0x716a) b 8 0x6a ∧ First (lay b 3 0x716a) b 34 := by
  have u : inspect on 34 3 0x716a=true := by decide +kernel
  obtain ⟨a,y,k,r⟩ := inspected u b
  refine ⟨⟨lower _ _ _,?_⟩,⟨a.2.current,?_⟩,fun j l => (a.1 j l).2⟩
  · intro i hi
    rw [upper]
    exact (show ∀ j : Fin 8,(0x6a:Nat).testBit j.val=(0x716a:Nat).testBit j.val
      by decide) ⟨i,hi⟩
  rw [r,top]
  exact k

theorem highSharp (b : Int) : Loaded (lay b 3 0x17a) b 8 0x7a ∧
    ¬hit (run (lay b 3 0x17a) 8) b := by
  have u : inspect (fun _ _ => true) 9 3 0x17a=true := by decide +kernel
  refine ⟨⟨lower _ _ _,?_⟩,((inspected u b).1.1 8 (by decide)).2⟩
  intro i hi
  rw [upper]
  exact (show ∀ j : Fin 8,(0x7a:Nat).testBit j.val=(0x17a:Nat).testBit j.val
    by decide) ⟨i,hi⟩

end Rule30.QueueVeto.Gate
