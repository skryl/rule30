import Rule30.CouplerNandWire
import Rule30.CanalAncestryTest

/-! Either second-tap location gives a literal NAND output at 29
two ticks later. All four branches tolerate arbitrary eastern data. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Nand
open Plan.Packed Repetition

def key (near a b : Bool) :=
  0x04fc14be + 2^30*a.toNat + 2^(27+near.toNat)*(!b).toNat

def Gate (x : Row) (d : Int) (near a b : Bool) :=
  Lower x d 2 ∧ Has x (d+1) 31 (key near a b)

def output (near a b : Bool) (z : Nat) :=
  evolve (join 1 2 3 (join 1 31 (key near a b) z)) 2

private theorem checked : ∀ near a b : Bool, ∀ z∈[0,1,2,3],
    let y := output near a b z
    agree 28 y 0x018b50c7=true ∧ y.testBit 28=(!(a && b)) ∧
    (y.testBit 28=false → y.testBit 29=true ∧ y.testBit 30=false) := by decide +kernel

variable {x : Row} {d : Int} {near a b : Bool}

theorem Gate.contacts (h : Gate x d near a b) :
    x (d+31)=a ∧ x (d+28+↑near.toNat)=(!b) := by
  have g := h.2 30 (by decide)
  have f := h.2 (27+near.toNat) (by cases near <;> decide)
  rw [show d+1+↑(30:Nat)=d+31 by omega] at g
  rw [show d+1+↑(27+near.toNat:Nat)=d+28+↑near.toNat by omega] at f
  rw [←g,←f]
  cases near <;> cases a <;> cases b <;> decide +kernel

theorem Gate.early (h : Gate x d near a b) : trace x d 2 2 := by
  have u : ¬hit x d := by
    rw [hit,h.1.current]
    exact fun h => (by decide : clock 2≠false) h.1
  have r := h.1.next u
  have v : ¬hit (step x) d := by
    have p : x (d+1)=false := by
      rw [show d+1=d+1+↑(0:Nat) by omega,←h.2 _ (by decide)]
      cases near <;> cases a <;> cases b <;> decide
    have q : x (d+1+1)=true := by
      rw [show d+1+1=d+1+↑(1:Nat) by omega,←h.2 _ (by decide)]
      cases near <;> cases a <;> cases b <;> decide
    intro s
    have w := s.2
    rw [step,show d+1-1=d by omega,h.1.current,p,q] at w
    contradiction
  refine ⟨?_,r.next v⟩
  intro i l
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact ⟨h.1,u⟩
  exact ⟨r,v⟩

theorem Gate.compute (h : Gate x d near a b) :
    Wire (run x 2) d ∧ run x 2 (d+29)=(!(a && b)) := by
  have f : Has x (d-1) 2 3 := by
    intro i l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [show d-1+↑(0:Nat)=d-↑(1:Nat) by omega,h.1];decide
    rw [show d-1+↑(1:Nat)=d-↑(0:Nat) by omega,h.1];decide
  obtain ⟨z,u,k⟩ := Ancestry.tailPair x (d+1+↑(31:Nat))
  have g := h.2.append k
  rw [show d+1=d-1+↑(2:Nat) by omega] at g
  have q : Has (run x 2) (d+1) 31 (output near a b z) := by
    rw [show d+1=d-1+↑(2:Nat) by omega]
    exact (f.append g).after _ (by decide)
  obtain ⟨r,l,n⟩ := checked near a b z u
  have c := q 28 (by decide)
  have e := q 29 (by decide)
  have m := q 30 (by decide)
  rw [show d+1+↑(28:Nat)=d+29 by omega] at c
  rw [show d+1+↑(29:Nat)=d+30 by omega] at e
  rw [show d+1+↑(30:Nat)=d+31 by omega] at m
  refine ⟨⟨h.early.2,q.replace (by decide) r,?_⟩,c.symm.trans l⟩
  rw [←c,←e,←m]
  exact n

theorem Gate.fire (h : Gate x d near a b) (g : (a && b)=false) :
    trace x d 2 74 ∧ Pulse (run x 74) d := by
  obtain ⟨w,v⟩ := h.compute
  rw [g] at v
  obtain ⟨r,l⟩ := w.fire v
  rw [←run_add] at l
  refine ⟨⟨?_,?_⟩,l⟩
  · intro i q
    by_cases k : i<2
    · exact h.early.1 _ k
    rw [show i=2+(i-2) by omega,run_add,←Nat.add_assoc]
    exact r.1 _ (by omega)
  rw [show 74=2+72 by decide,run_add]
  exact r.2

theorem Gate.lock (h : Gate x d near true true) :
    Off x d ∧ Locked (run x 44) d 46 := by
  obtain ⟨w,v⟩ := h.compute
  have g := w.silent v
  rw [show 44=2+42 by decide,run_add]
  exact ⟨h.early.off g.1,g.2⟩

theorem Gate.breaks (h : Gate x d near a b) (g : (a && b)=false) (n : Nat) :
    Broken (run x) (d-41*↑n) (74+129*n+1) := by
  have z := h.fire g
  have p := deliver z.1 z.2 n
  exact missing (downstream h.1 n) p.1 p.2 (by omega) (by omega)

theorem Gate.correct (h : Gate x d near a b) (n : Nat) :
    Failed (run x) (d-41*↑n) ↔ (a && b)=false := by
  constructor
  · intro z
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    exact False.elim (repeats h.1 h.lock.1 n z)
  exact fun g => (h.breaks g n).fails

end Nand
end Rule30.Coupler
