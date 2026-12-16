import Rule30.TrackQuorumTripleGap

/-! Lift an input-independent strobe path to a path on all raw
ticks. Its only nonblank readings repeat the original strobe bit
three times, at dates determined without seeing that bit. -/
namespace Rule30.TrackQuorum.Triple
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Ray := Nat → Int

def Stable (p : CTS.Program) (r : Ray) :=
  ∀w t m,(panel p).after ((Queue.code p).row w) (t+4^stage t*m) (r t)=
    (panel p).after ((Queue.code p).row w) t (r t)

def sampled (p : CTS.Program) (r : Ray) (x : Row) (t : Nat) :=
  (panel p).after x t (r t)

def position (p : CTS.Program) (r : Ray) (u : Nat) : Int :=
  let t := index p u
  (if day p t u then r t else Queue.stop p+1)+u

def raw (p : CTS.Program) (r : Ray) (x : Row) (u : Nat) :=
  run x u (position p r u)

theorem shift {p : CTS.Program} {r : Ray} (h : Stable p r) (w : Word) (t i j : Nat) :
    run ((Queue.code p).row w) (put p t i j) (r t+↑(put p t i j))=
      sampled p r ((Queue.code p).row w) t := by
  obtain ⟨m,e⟩ := repeatDate p t i j
  rw [e]
  exact h w t m

theorem replica {p : CTS.Program} {r : Ray} (h : Stable p r) (w : Word)
    {t u : Nat} (d : day p t u) :
    raw p r ((Queue.code p).row w) u=sampled p r ((Queue.code p).row w) t := by
  rw [raw,position]
  rw [(within d).2.2,if_pos d]
  rcases d with rfl|rfl|rfl <;> exact shift h w t _ _

theorem path {p : CTS.Program} {r : Ray} (h : Stable p r) (w : Word) :
    raw p r ((Queue.code p).row w)=copies p (sampled p r ((Queue.code p).row w)) := by
  funext u
  by_cases e : day p (index p u) u
  · exact (replica h w e).trans (value _ e).symm
  rw [raw,position,copies,if_neg e]
  rw [if_neg e]
  have l : ∀i>Queue.stop p,((Queue.code p).row w) i=false := by
    intro i a
    rw [Queue.encoded]
    exact Queue.outside p w i (.inr a)
  exact (Pulse.dark l u).2 _ (by omega)

theorem transfer {p : CTS.Program} {r : Ray} (h : Stable p r) (w : Word) (u : Nat) :
    fires (raw p r ((Queue.code p).row w)) u=true ↔
      ∃t,u=a p t ∧ TrackPairRead.Serial.fires (sampled p r ((Queue.code p).row w)) t=true := by
  rw [path h,coincidence]

theorem time (p : CTS.Program) (t : Nat) :
    t<a p t ∧ a p t<72*P p*(t+1)*(t+2) := by
  have g := order p t
  have v := cost p t
  have x := Nat.le_mul_of_pos_left t (positive p)
  have y := (wide p t).1
  have z : width p t≤base p t := Nat.le_mul_of_pos_left _ (by omega : 0<9*(t+1))
  omega

end Rule30.TrackQuorum.Triple
