import Rule30.ForwardLoomBraidPulse110Clock

/-! Finite cones for a phase-free marker. Consider the same column
for seven ordinary ticks, starting at offset r of a turn and
relative site −⌊r/2⌋. Every false start is refuted inside this
turn's one command, eight data bits and two eastern bits. -/
namespace Rule30.ForwardLoom.Braid.Pulse110
open Routing.Op (LeftEq readied)
open Packet (Has evolve)
open Plan.Packed (join pack pack_lt pack_bit)

def raw (s : Phase) (u : Bool) (e : Nat) :=
  join 1 27 (bits u) (join 1 8 (stored s.data) e)
def sample (s : Phase) (u : Bool) (e t j : Nat) :=
  (evolve (raw s u e) t).testBit (27-j-t)
def marker (x : Row) (t : Nat) (j : Int) :=
  ∀i : Fin 7,run x (t+i.val) j=decide (i.val=5)

set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

theorem rejected (s : Phase) : ∀u : Bool,∀e : Fin 4,∀r : Fin 18,
    (r.val=0 ∧ u=true ∧ s=.low) ∨
    ¬∀i : Fin 7,r.val/2+(r.val+i.val)≤27 → r.val+i.val≤10+r.val/2-1 →
      sample s u e.val (r.val+i.val) (r.val/2)=decide (i.val=5) := by
  cases s <;> decide +kernel

theorem emitted : ∀e : Fin 4,∀i : Fin 7,
    sample .low true e.val i.val 0=decide (i.val=5) := by
  decide +kernel

theorem shortTable (s : Phase) : ∀u : Bool,∀e : Fin 4,
    let v := sample s u e.val 5 0
    ((v=true ∧ sample s u e.val 6 0=false) ↔ u=true ∧ s=.low) ∧
    ((sample s u e.val 5 1=true ∧ v=true) ↔ u=true ∧ s=.low) := by
  cases s <;> decide +kernel

theorem localRun {x : Row} {s : Phase} {u : Bool} (cmd : Has x (-27) 27 (bits u))
    (h : Holds x s.data) :
    ∃e : Fin 4,∀t j : Nat, j+t≤27 → t≤10+j-1 → run x t (-↑j)=sample s u e.val t j := by
  let tail (i : Nat) := x (0+↑(8:Nat)+i)
  have more := Packet.Has.append h (show Has x (0+↑(8:Nat)) 2 (pack tail 2) by
    intro i g
    simp only [tail,pack_bit,g,decide_true,Bool.true_and])
  refine ⟨⟨pack tail 2,pack_lt _ _⟩,?_⟩
  intro t j a b
  have z := (cmd.append more).after t (m:=37-2*t) (by omega)
  have g := z (27-j-t) (by omega)
  rw [show (-27:Int)+↑t+↑(27-j-t)= -↑j by omega] at g
  exact g.symm

theorem localIff {x : Row} {s : Phase} {u : Bool} (l : Has x (-27) 27 (bits u))
    (h : Holds x s.data) (r : Fin 18) :
    marker x r.val (-↑(r.val/2)) ↔ r.val=0 ∧ u=true ∧ s=.low := by
  obtain ⟨e,k⟩ := localRun l h
  constructor
  · intro m
    rcases rejected s u e r with a|b
    · exact a
    exact False.elim (b (fun i f g => (k _ _ f g).symm.trans (m i)))
  rintro ⟨a,rfl,rfl⟩ i
  rw [a,Nat.zero_add,k _ _ (by omega) (by omega)]
  exact emitted _ _

end Rule30.ForwardLoom.Braid.Pulse110
