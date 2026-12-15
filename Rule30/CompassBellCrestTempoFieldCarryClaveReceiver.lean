import Rule30.CompassBellCrestTempoFieldCarryClaveDiagonal

/-! One tick after the fourth raw bit reaches site twenty-three, the period-fourteen comparison at site twenty-four fails for the first time. The comparison runs from startup. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def received (j : Nat) := stamp j+4
def beatLost (r : Nat → Row) (t : Nat) := 14≤t ∧ r t 24≠r (t-14) 24
def firstBeat (r : Nat → Row) (t : Nat) := beatLost r t ∧ ∀s,s<t → ¬beatLost r s

variable {r : Nat → Row} {w : Word} {i j t : Nat} {b : Bool} {d : Edits}

theorem Carries.quiet (g : Carries r j b) (l : t<received j) : ¬beatLost r t := by
  rintro ⟨a,c⟩
  have e := (g 24 (by decide) (by decide)).1
  apply c
  have k (n : Nat) (u : n<received j) :
      r n 24=(Mast.fixed true (phase n)).testBit 24 :=
    (e n u).trans (wide n 24 (by decide))
  rw [k _ l,k _ (by omega),show phase (t-14)=phase t by unfold phase;omega]

theorem Carries.fed (g : Carries r j b) :
    r (received j-14) 24=false ∧ r (received j) 24=b ∧
      r (received j) 24=(!r (stamp j+3) 23) := by
  have q : r (received j-14) 24=(Mast.fixed true (phase (received j-14))).testBit 24 :=
    ((g 24 (by decide) (by decide)).1 _ (by unfold received stamp;omega)).trans
      (wide _ _ (by decide))
  change _ ∧ r (tick j+24) ↑(24:Nat)=b ∧ r (tick j+24) ↑(24:Nat)=(!r (tick j+23) ↑(23:Nat))
  rw [q,show phase (received j-14)=10 by unfold phase received stamp tick;omega,
    g.raw 24 (by decide) (by decide),g.raw 23 (by decide) (by decide)]
  cases b <;> decide

theorem Carries.signal (g : Carries r j b) : beatLost r (received j) ↔ b=true := by
  rw [beatLost,and_iff_right (by unfold received stamp tick;omega),g.fed.1,g.fed.2.1]
  cases b <;> decide

theorem Carries.receive (g : Carries r j b) : firstBeat r (received j) ↔ b=true := by
  rw [firstBeat,and_iff_left (fun _ l => g.quiet l),g.signal]

theorem Carries.relay (g : Carries r j b) :
    (diagonal r (stamp j)=Siren.flag ↔ beatLost r (received j)) ∧
    (FirstFlag r (stamp j) ↔ firstBeat r (received j)) := by
  rw [g.firstFlag,g.receive,g.signal,g.word]
  cases b <;> decide

def Stream (r : Nat → Row) (s : Nat → Bool) :=
  ∀j,(∀i,i<j → s i=false) → Carries r j (s j)

theorem Driven.stream (g : Driven r w) : Stream r (symbol w) := fun _ h => g.carries h

theorem emitted (w : Word) (d : Edits) : Stream (diagnostic w d) (updated w d) :=
  fun _ h => carries h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
