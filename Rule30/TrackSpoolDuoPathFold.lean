import Rule30.TrackSpoolDuoPathInput

/-! Fuse the two instruction walks, including their potentially
different broadcast choices, into a two-bit triangular action
per original symbol. Every output mask is a finite table indexed
by two control hypotheses, the incoming carry and this symbol. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 450000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g b : Bool)

def block (a : Bool) (t : Chunk n) :=
  let k := (t.1,pass p (prep p q) a t.2)
  if Twin.mode (p q)=.prefix then release p g k else k

def process (a : Bool) (v : Layout n) :=
  let k := flow p (prep p q) a v
  if Twin.mode (p q)=.prefix then send p g k else k

theorem processCons (a : Bool) (t : Chunk n) (v : Layout n) :
    process p q g a (t::v)=block p q g a t ::
      process p q g (carry (Twin.controller p) a t.2) v := by
  obtain ⟨k,u⟩ := t
  simp only [process,flow,block]
  split <;> rfl

theorem processNil (a : Bool) : process p q g a []=[] := by
  rw [process]
  split <;> rfl

def gateAt (t : Sym (Cell n)) : Action :=
  ⟨carry (Twin.controller p) false (atom t).2,
    fun a => carry (Twin.controller p) false (block p q g a (atom t)).2⟩

def once (s : Q) (t : Sym (Cell n)) := block p q g s.lo (atom t)
def twice (s : Q) (t : Sym (Cell n)) := block p (Pair.dest p q g) b s.hi (once p q g s t)

theorem advanceAt (s : Q) (t : Sym (Cell n)) :
    advance (gateAt p q g t) s=
      ⟨carry (Twin.controller p) s.lo (atom t).2,
        carry (Twin.controller p) s.hi (once p q g s t).2⟩ := by
  rw [advance,gateAt]
  dsimp only
  rw [←carryXor,←carryXor]
  rfl

def encode (t : Chunk n) := (Twin.symbols n).raw (Twin.controller p) t.2
def mask₀ : Table (Cell n) := fun _ t => encode p (atom t)
def mask₁ : Table (Cell n) := fun s t => encode p (once p q g s t)
def mask₂ : Table (Cell n) := fun s t => encode p (twice p q g b s t)

theorem wordCons (t : Chunk n) (v : Layout n) :
    word p (t::v)=encode p t ++ word p v := by
  obtain ⟨d,t⟩ := t
  rw [word,flatCons,encode,word]
  simp only [Alphabet.raw,Alphabet.tape,List.flatMap_append]

theorem original (s : Q) (v : Tape n) :
    output (gateAt p q g) (mask₀ p) s v=word p (v.map atom) := by
  induction v generalizing s with
  | nil => rfl
  | cons t v ih => rw [output,List.map_cons,wordCons,ih];rfl

theorem expanded (s : Q) (v : Tape n) :
    output (gateAt p q g) (mask₁ p q g) s v=word p (process p q g s.lo (v.map atom)) := by
  induction v generalizing s with
  | nil => rw [List.map_nil,processNil];rfl
  | cons t v ih =>
    rw [output,List.map_cons,processCons,wordCons,ih,advanceAt]
    rfl

theorem repeated (s : Q) (v : Tape n) :
    output (gateAt p q g) (mask₂ p q g b) s v=
      word p (process p (Pair.dest p q g) b s.hi (process p q g s.lo (v.map atom))) := by
  induction v generalizing s with
  | nil => rw [List.map_nil,processNil,processNil];rfl
  | cons t v ih =>
    rw [output,List.map_cons,processCons,processCons,wordCons,ih,advanceAt]
    rfl

end Rule30.TrackSpool.Duo.Twins.Path
