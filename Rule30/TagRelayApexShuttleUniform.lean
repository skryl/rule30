import Rule30.TagRelayApexShuttleTerminal

/-! A single encoding for every input length. A finite command supply
loads one literal per record, performs ten physical Bobbin pops, and
releases a guarded bit to the fixed 64-site detector. Only the number
of records determines the layout and possible first match date. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load.Uniform
open Rotor.Front.Pair.Compass.DoubleTape
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (State pop)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

def goal (i : Nibble) := decide (i=14)
def steps (u : Word) := u.length+10
def total (u : Word) := 541959*(steps u+1)
def due (u : Word) := Remote.date (total u) (Remote.index (total u))
def work (u : Word) := Terminal.seed (jobs u.reverse) waiting (steps u) goal
def flag (u : Word) := Terminal.hit goal (label u.reverse (steps u))
def encoder : Encoding := Remote.encode 38 work total

theorem terminal (u : Word) : Remote.Terminal (work u) (total u) (!flag u) :=
  Terminal.terminal _ _ _ _

theorem encoded (u : Word) :
    encoder.row u=Rotor.Front.shift (work u) (Remote.site (Remote.index (total u))) :=
  Remote.physical _ (terminal u) (Terminal.blank _ _ _ _)

theorem location (u : Word) : 3<encoder.start u := Remote.before _ _ _ _

theorem size (u : Word) :
    25*total u+2151≤(encoder.data u).length ∧ (encoder.data u).length≤25*total u+2251 := by
  simp only [encoder,Remote.encode,List.length_ofFn]
  have h := Remote.linear 38 (total u)
  omega

/-- The raw FIFO controller remains visible, up to and including
the tenth return, on the actual translated row. -/
theorem observed (u : Word) (k : Nat) (l : k≤steps u) :
    Spool.read (Rotor.Front.shift (run (encoder.row u) (541959*k)) (-Remote.site (Remote.index (total u))))=
      label u.reverse k := by
  rw [encoded,Remote.translated]
  have z (x : Row) (j : Int) : Rotor.Front.shift (Rotor.Front.shift x j) (-j)=x := by
    funext k
    simp [Rotor.Front.shift,show k + -j + j=k by omega]
  rw [z]
  exact Terminal.observed _ _ _ _ _ l

theorem first_flag (u : Word) (t : Nat) :
    Remote.First (encoder.row u) t ↔ t=due u ∧ flag u=true := by
  rw [encoded,(terminal u).first (Nat.le_refl _)]
  simp [due]

theorem eventually (u : Word) :
    Remote.alarm.eventually (encoder.row u) ↔ flag u=true := by
  rw [encoded,(terminal u).eventually (Nat.le_refl _)]
  simp

theorem selection (i : Nibble) (a : used 1 i=true) :
    Terminal.hit goal i=true ↔ i=5 := by decide +revert +kernel

theorem status {s : State} (a : Stable s) : (pop s).ones=[] ↔ s.ones=[] := by
  rcases a with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {l m r : Nat}

theorem sufficient (h : Fits l m r) :
    (pops (output m r) 10).ones=[] ↔ ∃n,(pops (output m r) n).ones=[] := by
  have a : Stable (pops (output m r) 10) :=
    (by decide +kernel : ∀u v : ForwardLoom.Bobbin.Fifo.Digit,
      (u=1 ∨ u=2 ∨ u=4) → (v=1 ∨ v=2) → Stable (pops ⟨0,[u,v]⟩ 10)) _ _ h.2.1 h.2.2
  constructor
  · exact fun z => ⟨10,z⟩
  rintro ⟨n,p⟩
  by_cases d : n≤10
  · have z := persists p (10-n)
    rw [←pops_add,Nat.add_sub_of_le d] at z
    rwa [z]
  have z (k : Nat) : Stable (pops (output m r) (10+k)) ∧
      ((pops (output m r) (10+k)).ones=[] ↔ (pops (output m r) 10).ones=[]) := by
    induction k with
    | zero => exact ⟨a,Iff.rfl⟩
    | succ j ih =>
      rw [←Nat.add_assoc,pops]
      exact ⟨stable_next ih.1,(status ih.1).trans ih.2⟩
  exact (z (n-10)).2.mp (by rwa [Nat.add_sub_of_le (by omega)])

theorem result (h : Fits l m r) :
    flag (records l m r)=true ↔
      ∃t,line ForwardLoom.Bobbin.source (ForwardLoom.Bobbin.Fifo.load (records l m r)) t=[] := by
  have p := follows h 10
  have c (v : Word) : cursor v (v.length+10)=1 := by
    rw [cursor,Nat.mod_eq_of_lt (by unfold period;omega),Nat.add_sub_cancel_left]
    rfl
  dsimp only at p
  rw [c] at p
  rw [flag,steps,reverse,show (records l m r).length=(records r m l).length by
    rw [length,length];omega,selection _ p.1,empty_iff _ _ p.1,p.2,sufficient h,equivalent h]

/-- Read exactly one source bit per group of five. The final single
zero carries no data. -/
def decode : Word → Word
  | _::_::b::_::_::w => b::decode w
  | _ => []

theorem parse (u : Word) : decode (ForwardLoom.Bobbin.Fifo.load u)=u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [ForwardLoom.Bobbin.Fifo.load,List.flatMap_cons,List.append_assoc,←ForwardLoom.Bobbin.Fifo.load]
    cases b <;> exact congrArg (_ :: ·) ih

def raw : Encoding := {encoder with start:=encoder.start ∘ decode,data:=encoder.data ∘ decode}

private theorem pullback (e : Encoding) (f : Word → Word) (w : Word) :
    ({e with start:=e.start ∘ f,data:=e.data ∘ f} : Encoding).row w=e.row (f w) := rfl

theorem installed (u : Word) :
    raw.row (ForwardLoom.Bobbin.Fifo.load u)=encoder.row u :=
  (pullback encoder decode _).trans (congrArg encoder.row (parse u))

theorem physical (h : Fits l m r) :
    let w := ForwardLoom.Bobbin.Fifo.load (records l m r)
    Remote.alarm.eventually (raw.row w) ↔ ∃t,line ForwardLoom.Bobbin.source w t=[] := by
  dsimp only
  rw [installed,eventually,result h]

theorem first (h : Fits l m r) (t : Nat) :
    let w := ForwardLoom.Bobbin.Fifo.load (records l m r)
    Remote.First (raw.row w) t ↔
      t=due (records l m r) ∧ ∃j,line ForwardLoom.Bobbin.source w j=[] := by
  dsimp only
  rw [installed,first_flag,result h]

end Rule30.TagRelay.Apex.Pin.Shuttle.Load.Uniform
