import Rule30.BobbinHingeDispatch

/-! One common suffix can realize any destination state separately on all four histories. The first three use identical cleanup time. The fourth has its own finite cleanup after the trailing descendants have vanished. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

def delay := max (Fifo.Recover.time (remnant 0))
  (max (Fifo.Recover.time (remnant 1)) (Fifo.Recover.time (remnant 2)))

theorem erasers (d : Case → State) :
    ∃s : Lane → Tape,∀i,turns ⟨last (lane i),remnant i++s i⟩ delay=d (lane i) := by
  have f (i : Lane) : ∃v,turns ⟨last (lane i),remnant i++v⟩ delay=d (lane i) := by
    have h : Fifo.Recover.time (remnant i)≤delay := by
      have e : ∀j : Lane,j=0 ∨ j=1 ∨ j=2 := by decide
      unfold delay
      rcases e i with rfl|rfl|rfl <;> omega
    obtain ⟨w,g⟩ := Fifo.Recover.arbitrary (last (lane i)) _ _ h
    exact ⟨_,(g (d _)).1⟩
  obtain ⟨x,hx⟩ := f 0
  obtain ⟨y,hy⟩ := f 1
  obtain ⟨z,hz⟩ := f 2
  refine ⟨fun i=>if i=0 then x else if i=1 then y else z,?_⟩
  intro i
  dsimp only
  have e : ∀j : Lane,j=0 ∨ j=1 ∨ j=2 := by decide
  rcases e i with rfl|rfl|rfl
  · rw [if_pos rfl];exact hx
  · rw [if_neg (by decide),if_pos rfl];exact hy
  rw [if_neg (by decide),if_neg (by decide)]
  exact hz

def cost (n : Nat) (z : Case) := if z=.down then 6+n else 8+delay

theorem arbitrary (d : Case → State) :
    ∃(u : Tape) (n : Nat),∀z : Case,turns ⟨4,digits z++u⟩ (cost n z)=d z := by
  obtain ⟨s,r⟩ := erasers d
  obtain ⟨n,h⟩ := Hinge.insert (last .down) front (back s)
  obtain ⟨v,g⟩ := h n (Nat.le_refl _) (d .down)
  refine ⟨stream s v,n,?_⟩
  have b (i : Lane) :
      turns ⟨4,digits (lane i)++stream s v⟩ (8+delay)=d (lane i) := by
    rw [Fifo.turns.add,enters,r]
  intro z
  cases z
  · rw [cost,if_neg (by decide)];exact b 0
  · rw [cost,if_neg (by decide)];exact b 1
  · rw [cost,if_neg (by decide)];exact b 2
  rw [cost,if_pos rfl,Fifo.turns.add,fourthEntry,g]


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
