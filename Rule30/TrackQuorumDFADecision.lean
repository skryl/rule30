import Rule30.TrackQuorumDFAVerdict
import Rule30.TrackQuorumDFAPad
import Rule30.TrackBeaconExtent

/-! If a correct stationary reader has no binary code in its waiting
language, two finite-prefix probes give a total CM2 decision procedure.
The Lean statement proves eventual return of the probes and correctness
of every returned Boolean. No computability axiom is used. -/
namespace Rule30.TrackQuorum.DFA.Predict
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin
open Two.CM (State Table Terminates)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

structure Source where
  program : CTS.Program
  input : Table → State → Word
  grows : ∀p s,s.x≤(input p s).length

def fixed : Source where
  program := Track.Fixed.source
  input p s := Track.Fixed.input (Two.CM.program p) (Two.CM.start p s)
  grows p s := TrackBeacon.Extent.fixed (Two.CM.program p) (Two.CM.start p s)

def twin : Source where
  program := Track.Twin.Fixed.program
  input p s := Track.Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s)
  grows p s := TrackBeacon.Extent.small (Two.CM.program p) (Two.CM.start p s)

def Source.supply (L : Source) (i : Int) (p : Table) (s : State) :=
  sample ((Queue.code L.program).row (L.input p s)) i

def Source.alternate (L : Source) (p : Table) (s : State) :=
  Pad.pad p s ((L.input p s).length+1)

theorem Source.different (L : Source) (p : Table) (s : State) :
    L.input p s≠L.input (L.alternate p s).1 (L.alternate p s).2 := by
  have h := L.grows (L.alternate p s).1 (L.alternate p s).2
  intro e
  rw [←e,alternate,Pad.amount] at h
  omega

variable {α : Type}

def Solves (M : Reader α) (q : α) (L : Source) (i : Int) :=
  ∀p s,Accept M q (L.supply i p s) ↔ Terminates p s

def race (u v : Option Bool) := match u with
  | none => v
  | some b => some b

def answer (M : Reader α) (mark : α → Bool) (n : Nat) (q : α)
    (L : Source) (i : Int) (p : Table) (s : State) (t : Nat) :=
  let z := L.alternate p s
  race (inspect M mark n q (L.supply i p s) t)
    (inspect M mark n q (L.supply i z.1 z.2) t)

/-- Search t = 0, 1, 2, ... until a Boolean is returned. Every
nonempty answer is correct, even if it is not the earliest one. -/
def Decides (test : Table → State → Nat → Option Bool) :=
  ∀p s,(∃t b,test p s t=some b) ∧ ∀t b,test p s t=some b → (b=true ↔ Terminates p s)

variable {M : Reader α} {q : α} {pool : List α} {mark : α → Bool}
variable {L : Source} {i : Int}

theorem second (cap : Covers M pool) (u : Faithful M mark) (h : Solves M q L i)
    (p : Table) (s : State) (t : Nat) (b : Bool)
    (d : answer M mark pool.length q L i p s t=some b) : b=true ↔ Terminates p s := by
  rw [answer] at d
  cases e : inspect M mark pool.length q (L.supply i p s) t with
  | some c =>
    rw [e,race] at d
    cases d
    exact (sound cap u e).trans (h p s)
  | none =>
    rw [e,race] at d
    exact (sound cap u d).trans ((h _ _).trans (Pad.identical _ _ _))

theorem ready (cap : Covers M pool) (thin : ¬Binary M q pool.length)
    (u : Faithful M mark) (L : Source) (i : Int) (p : Table) (s : State) :
    ∃t b,answer M mark pool.length q L i p s t=some b := by
  classical
  obtain ⟨v,g⟩ := dichotomy cap thin L.program i
  by_cases w : L.input p s=v
  · let z := L.alternate p s
    have d : L.input z.1 z.2≠v := fun e => L.different p s (w.trans e.symm)
    obtain ⟨t,b,h⟩ := complete u pool.length (g _ d)
    refine ⟨t,?_⟩
    rw [answer]
    cases e : inspect M mark pool.length q (L.supply i p s) t with
    | some c => exact ⟨c,rfl⟩
    | none => exact ⟨b,h⟩
  obtain ⟨t,b,h⟩ := complete u pool.length (g _ w)
  refine ⟨t,b,?_⟩
  change inspect M mark pool.length q (L.supply i p s) t=some b at h
  rw [answer]
  rw [h,race]

theorem decision (cap : Covers M pool) (thin : ¬Binary M q pool.length)
    (u : Faithful M mark) (h : Solves M q L i) :
    Decides (answer M mark pool.length q L i) :=
  fun p s => ⟨ready cap thin u L i p s,second cap u h p s⟩

theorem fixedDecision (cap : Covers M pool) (thin : ¬Binary M q pool.length)
    (u : Faithful M mark) (h : ∀p s,Accept M q (sample
      (Track.Fixed.encoding.row (Track.Fixed.input (Two.CM.program p) (Two.CM.start p s))) i)
        ↔ Terminates p s) :
    Decides (answer M mark pool.length q fixed i) :=
  decision (L:=fixed) (i:=i) cap thin u h

theorem twinDecision (cap : Covers M pool) (thin : ¬Binary M q pool.length)
    (u : Faithful M mark) (h : ∀p s,Accept M q (sample
      (Track.Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)) i) ↔ Terminates p s) :
    Decides (answer M mark pool.length q twin i) :=
  decision (L:=twin) (i:=i) cap thin u h

end Rule30.TrackQuorum.DFA.Predict
