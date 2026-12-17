import Rule30.BobbinPinLayout

/-! One ordinary Rule 30 update generates AND. The receiver uses exactly that cell. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def ready (a b : Bool) := frame (load a b) gate
def altered (a b : Bool) := CyclicScan.Duet.change (ready a b) pin true

structure Aligned (z : Row) : Prop where
  loaded : Loaded z level
  zero : z level=false

theorem padAt (a b : Bool) (i : Int) (l : i≤pin) : stage a b i=pad i := by
  by_cases f : i<pin
  · rw [stage,if_pos f]
  rw [show i=pin by omega,←prepared,(literal _ _).2.1,pad,
    Copper.upper _ _ _ _ _ (by decide : level≤pin)]

theorem assembled (a b : Bool) : Aligned (ready a b) ∧ ready a b pin=(a && b) := by
  have z := literal a b
  dsimp only at z
  constructor
  · constructor
    · constructor
      intro i l
      rw [ready,gate,Ruler.add,prepared]
      have m : frame pad 1 i=strip (level-3) i := Copper.lower _ _ _ _ _ l
      rw [←m,frame,frame]
      apply light_cone
      exact fun j _ h => padAt _ _ _ (by unfold pin level at *;omega)
    rw [ready,gate,HiddenTile.advance,z.1,show level+1=pin by decide,z.2.1]
    simp [localRule]
  rw [ready,gate,HiddenTile.advance,z.2.1,z.2.2.1,z.2.2.2]
  cases a <;> cases b <;> rfl

theorem reversed (a b : Bool) : Aligned (altered a b) ∧ altered a b pin=(!(a && b)) := by
  obtain ⟨u,h⟩ := assembled a b
  refine ⟨⟨⟨?_⟩,?_⟩,?_⟩
  · intro j l
    rw [altered,CyclicScan.Duet.change.other _ _ _ (by unfold level pin at *;omega),
      u.loaded.lower _ l]
  · rw [altered,CyclicScan.Duet.change.other _ _ _ (by decide : level≠pin),u.zero]
  rw [altered,CyclicScan.Duet.change.bit,h,Bool.xor_true]

theorem Aligned.response {z : Row} (h : Aligned z) :
    Coupler.Panel (frame z 2) (level-3-31) ∧ frame z 2 (level-3)=z pin := by
  exact ⟨h.loaded.panel,by rw [h.loaded.output,h.zero,Bool.false_or];rfl⟩

theorem response (a b : Bool) :
    Coupler.Panel (run (load a b) trigger) port ∧
      run (load a b) trigger (port+31)=(a && b) := by
  obtain ⟨p,f⟩ := (assembled a b).1.response
  have h := f.trans (assembled a b).2
  rw [ready,←Ruler.add,←trigger] at p h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [port,show level-3-31+↑trigger-↑i=level-3-31-↑i+↑trigger by omega]
    exact p.1 _
  · intro i l
    rw [port,show level-3-31+↑trigger+1+↑i=level-3-31+1+↑i+↑trigger by omega]
    exact p.2 _ l
  rw [port,show level-3-31+↑trigger+31=level-3+↑trigger by omega]
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
