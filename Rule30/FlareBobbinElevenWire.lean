import Rule30.FlareBobbinElevenPacket

/-! A physical retry at arbitrary station depth and the protected side for every live two-bank board, including the two single-record inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Resend.Rise (Chain sealedAt Neutral)
open Ruler (frame)
open Fast (Clock Top)
variable {k j : Nat}

open ForwardLoom.Bobbin.Machine (Wire)

/-- This predicate selects a proved domain. No installer uses it. -/
def covered (s : Memory) := s.ones.length≤2 ∧
  (s=⟨1,[1]⟩ ∨ expects s.write (idOf s.ones)=false)

theorem wire (n : Nat) (w : Word) (p : covered (scan 0 w)) :
    Wire ForwardLoom.Bobbin.source (code n) n w := by
  let s := scan 0 w
  have f : (code n).row w=board n s.write (idOf s.ones) := place n w p.1
  have h : halts w ↔ drains (init s.write (idOf s.ones)) := by
    rw [matched s p.1]
    exact raw w
  constructor
  · rw [f];exact (socket ..).rest
  · intro y
    rw [f]
    have z := (classified s.write (idOf s.ones)).mp (h.mp y)
    rcases p.2 with e|e
    · change s=⟨1,[1]⟩ at e
      rw [e];exact retry n
    exact False.elim (Bool.false_ne_true (e.symm.trans z))
  intro y
  rw [f]
  exact protectedRun _ _ _ (fun g => y (h.mpr g))

theorem single (n : Nat) (b : Bool) :
    Wire ForwardLoom.Bobbin.source (code n) n (ForwardLoom.Bobbin.Fifo.load [b]) := by
  apply wire
  cases b
  · exact ⟨by decide,.inl rfl⟩
  exact ⟨by decide,.inr (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven
