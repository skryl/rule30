import Rule30.TrackPrismLamp

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

structure Cursor (P : CTS.Program) where
  phase : Fin P.size
  front : Nat
  tail : Nat
  age : Nat

def start (u : Word) (P : CTS.Program) : Cursor P :=
  ⟨⟨0,P.positive⟩,0,3*u.length,body u+1⟩

variable {u : Word} {P : CTS.Program} {s : Cursor P} {c : CTS.Config P}

def aligned (s : Cursor P) (c : CTS.Config P) :=
  s.phase=c.phase ∧ s.tail=limit s.front c.tape ∧ s.age=launch s.front c.tape

def head (u : Word) (s : Cursor P) :=
  raw u (s.age+2^s.front) (depth u (s.front+1))

def done (u : Word) (s : Cursor P) := lamp u s.front s.age

def advance (u : Word) (s : Cursor P) : Cursor P :=
  let b := head u s
  let w := if b then P.rules s.phase else []
  ⟨turn (P:=P) s.phase,s.front+3,s.tail+3*w.length,
    2^s.tail*body w+(s.age+Queue.skip s.front b)⟩

theorem init (u : Word) (P : CTS.Program) :
    aligned (start u P) (CTS.initial P u) := by
  refine ⟨rfl,?_,?_⟩
  · change 3*u.length=0+3*u.length;omega
  change body u+1=launch 0 u;rw [Queue.formula];simp

theorem headBit (g : aligned s c) : head u s=bit c.tape := by
  rw [head,g.2.2,direct]

theorem empty (g : aligned s c) : done u s=true ↔ CTS.halted c := by
  rw [done,g.2.2,calibrated];rfl

theorem transfer (g : aligned s c) (l : done u s=false) :
    aligned (advance u s) (CTS.next c) := by
  have q : ¬CTS.halted c := by
    intro v;rw [(empty g).mpr v] at l;contradiction
  have y := headBit (u:=u) g
  obtain ⟨x,z,d⟩ := g
  cases c with
  | mk i v =>
    cases v with
    | nil => exact False.elim (q rfl)
    | cons b v =>
      change s.phase=i at x;subst i
      change head u s=b at y
      change s.tail=limit s.front (b::v) at z
      change s.age=launch s.front (b::v) at d
      rw [advancePhase,advance,y]
      refine ⟨rfl,?_,?_⟩
      · rw [z,Queue.consLimit]
        simp only [limit,List.length_append];omega
      rw [z,Queue.consLimit,d,Queue.pop,Queue.added]

theorem admitted (g : aligned s c) :
    done u s=true ↔ OpenTo u (probe s.front s.age) (depth u (s.front+2)) := by
  rw [done,g.2.2,single]

end Rule30.TrackPrism
