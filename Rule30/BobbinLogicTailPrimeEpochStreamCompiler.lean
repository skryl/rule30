import Rule30.BobbinLogicTailPrimeEpochStreamRun
import Rule30.BobbinLogicTailPrimeEpochStreamLatch

/-!
A 28-cell controller for any periodic binary stream of sixteen commands.
On each beat a command either preserves or complements the first data bit.
The other cells are free to evolve. Unbounded register periods occur
behind the same controller, on the very same row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 65536

variable {d n c z r : Nat} {s : Tape}

def Choice.signal (p : Choice d n z c) (s : Tape) (j : Nat) :=
  Rule30.run (p.row s) (24*j) (↑(24*j:Nat)-↑d)

theorem Choice.actual (p : Choice d n z c) (h : Ready d n z) (hd : 14≤d) (s : Tape) (j : Nat) :
    p.signal s (j+1)=(p.signal s j ^^ c.testBit (j%16)) := by
  have q (i : Nat) : p.signal s i=p.snap s i d := (p.raw s i 0).symm
  rw [q,q]
  exact p.execute h hd s j

theorem Choice.levels (p : Choice d n z c) (h : Ready d n z) (e : Edge s r) (k : Nat) :
    ∃m≤r+768*2^k,
      (∀t, register d (p.row s) t m≠register d (p.row s) (384*2^k+t) m) ∧
      ∀t i j, Same (m+1) (register d (p.row s) (384*i+t))
          (register d (p.row s) (384*j+t)) ↔ i%2^(k+1)=j%2^(k+1) := by
  obtain ⟨m,l,u,g⟩ := Layers.levels (p.rest h s) (by decide) (d:=r)
    (by rw [p.initial];exact e) k
  exact ⟨m,l,fun t => (u t).2,g⟩

theorem choose (hc : c<65536)
    (h : includeTurns (d+2) (changes d n z 16) n 15=2^65536-1) :
    Nonempty (Choice d n z c) := by
  obtain ⟨i,l,r,g,f⟩ := complete hc h
  exact ⟨⟨i,l,r,g,f⟩⟩

namespace Latch

/-- Every stream can be selected before the operand is supplied. -/
theorem compiler (c : Fin 65536) : ∃ p : Choice 28 4116 words c.val, ∀s : Tape,
    Three.East (p.row s) 4 ∧
    (∀j, p.row s (-↑(28+j:Nat))=s j) ∧
    (∀j, p.signal s (j+1)=(p.signal s j ^^ c.val.testBit (j%16))) ∧
    Layers.Rest (p.stock s) 28 32 := by
  obtain ⟨p⟩ := choose c.isLt lists
  exact ⟨p,fun s => ⟨(Quad.Pulse.Beat.Toggle.installed _).1,p.west s,
    p.actual returns (by decide) s,p.rest returns s⟩⟩

end Latch
end Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
