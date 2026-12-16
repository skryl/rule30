import Rule30.PentaTollEastStrikeGridFifoOverwrite

/-! Keep a freshly sampled bit while writing and consuming a block
of any prescribed length. The bare eight-site packet distinguishes
empty from an occupied head zero with either trailing bit. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Block
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 650

abbrev Gate := Admission.Command
abbrev Bit := Option Bool

def packet : Bit → Bit → Quint.Label
  | _,none => 0
  | none,some b => Closed.packet (Closed.initial b)
  | some false,some b => if b then 2 else 3
  | some true,some b => if b then 1 else 4

def occupied (x : Row) := x 7 || !x 2
def tailDigit : Bit → StrikePort.Digit
  | none => 2
  | some b => Closed.initial b

def select (a : Gate) (q b : Bool) : Bit := if q then some (Admission.apply a b) else none

def card (a : Bool) : Station.Card :=
  ⟨if a then .high else .report,
    fun p => if p.1 && p.2 then 0 else if p.1 || p.2 then 1 else 3,false⟩

def args (a : Bool) : Bit → Bool × Bool
  | none => (false,false)
  | some true => (a,!a)
  | some false => (true,true)

def label : Bit → Quint.Label
  | none => 1
  | some q => Stem.label q

def ops (c : Bit) (g : Gate) : List (Fin 8) :=
  match c,g with
  | none,(false,false) => [2,6,1,4,5,6,2,5]
  | none,(false,true)  => [0,3,5,5,7,6,2,1]
  | none,(true,false)  => [1,4,6,4,6,2,3,7]
  | none,(true,true)   => [0,2,4,6,1,7,1,3]
  | some false,(false,false) => [2,6,1,5,6,2,1,4]
  | some false,(false,true)  => [0,0,5,0,0,7,5,7]
  | some false,(true,false)  => [0,3,0,2,7,6,2,7]
  | some false,(true,true)   => [0,0,4,7,0,7,5,0]
  | some true,(false,false) => [0,5,1,7,1,7,1,3]
  | some true,(false,true)  => [0,3,5,5,7,6,7,0]
  | some true,(true,false)  => [0,1,7,7,6,2,7,5]
  | some true,(true,true)   => [0,2,1,7,5,3,7,5]

def back (c : Bit) (g : Gate) : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ Memory.runOps (ops c g)
def path (c : Bit) (g : Gate) (y : Row) := Plate.strip (Strike.pack (back c g) y)
def station : Bit → Station.Card
  | none => Write.card
  | some a => card a
def load (a c : Bit) (g : Gate) (y : Row) :=
  East.circuit false (station a).slot (path c g (finish y))

def nextPacket (c : Bit) (g : Gate) (j : Quint.Label) :=
  packet c ([some g.1,none,some g.2,some false,some true][j.val]!)

theorem length (c : Bit) (g : Gate) : Strike.elapsed (back c g)=311336 := by
  rcases g with ⟨l,h⟩
  cases c with
  | none => decide +revert +kernel
  | some a => decide +revert +kernel

theorem phase (c : Bit) (g : Gate) (j : Quint.Label) :
    Strike.execute (back c g) (Memory.start (Drain.secondPhase j))=
      finalPhase (nextPacket c g j) := by
  rcases g with ⟨l,h⟩
  cases c with
  | none => decide +revert +kernel
  | some a => decide +revert +kernel

theorem fromPair (c : Bit) (g : Gate) (q b : Bool) :
    nextPacket c g (Write.digit (Write.pair q) b)=packet c (select g q b) ∧
    Quint.high (Write.digit (Write.pair q) b)=(!q) := by
  rcases g with ⟨l,h⟩
  cases c with
  | none => decide +revert +kernel
  | some a => decide +revert +kernel

theorem layout (a : Bool) (v : Bit) (b : Bool) :
    East.output false ((card a).dest (args a v)) b=label v ∧ Quint.high (label v)=v.isNone := by
  cases v with
  | none => decide +revert +kernel
  | some e => decide +revert +kernel

theorem preserve (c : Bit) (g : Gate) (v : Bit) : nextPacket c g (label v)=packet c v := by
  rcases g with ⟨l,h⟩
  rcases c with _|(_|_) <;> rcases v with _|(_|_) <;> rfl

theorem launch (a : Bool) (v : Bit) :
    Carries (card a).slot (packet (some a) v) ((card a).dest (args a v)) := by
  have d : (card a).mode.addr (args a v)=packet (some a) v := by
    cases a <;> rcases v with _|(_|_) <;> rfl
  rw [←d]
  intro x y h
  exact Station.Card.ordinary (c:=card a) (p:=args a v) (by cases a <;> rfl) h

variable {x y : Row} {n : Nat} {j : Quint.Label}

theorem observe (a : Bool) (v : Bit) (h : Held x y (packet (some a) v)) :
    occupied x=v.isSome ∧ x 7=(v.isSome && a) ∧ (∀b,v=some b → x 3=b) := by
  have l : x 7=(Two.Feedback.Five.packet (packet (some a) v)).testBit 7 :=
    Stem.sample h 7 (by decide)
  have r : x 2=(Two.Feedback.Five.packet (packet (some a) v)).testBit 2 :=
    Stem.sample h 2 (by decide)
  have t : x 3=(Two.Feedback.Five.packet (packet (some a) v)).testBit 3 :=
    Stem.sample h 3 (by decide)
  rw [occupied,l,r,t]
  cases a <;> rcases v with _|(_|_) <;> decide +kernel

theorem loadPins (a c : Bit) (g : Gate) (h : Pins x n y) :
    Pins (load a c g x) (524288+n) (load a c g y) := by
  have r := East.supplyPins (direct:=false) (station a).slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins (back c g) (finishPins h)))))
  rw [Drain.lengths.1,length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem route (c : Bit) (g : Gate) (h : Held x (path c g y) j) :
    run x 19 (-8)=Quint.high j ∧ Window x (Quint.high j) ∧ Sparse.Zone x (Quint.high j) ∧
    Holly.Held (run x 439462) y (finalPhase (nextPacket c g j)) := by
  let z := Strike.pack (back c g) y
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) j := h
  have a : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase j) :=
    ⟨by decide,f.launch⟩
  have v := Memory.train (cs:=Drain.front) (y:=marker z) a
  have s := Sparse.train (cs:=Drain.front) (y:=marker z) a
  rw [Drain.lengths.1,(Drain.phases j).1] at v s
  have w : Memory.Launch (run x 113211) (Strike.pack (back c g) y) (Drain.secondPhase j) :=
    Memory.second (y:=z) v.2
  have b := Memory.train (cs:=back c g) (y:=y) w
  have t := Sparse.train (cs:=back c g) (y:=y) w
  rw [length,(Drain.phases j).2.1,phase,←run_add,←run_add] at b
  rw [length,←run_add] at t
  exact ⟨f.pulse,⟨v.1,Quint.high j,id,b.1⟩,⟨s,_,t⟩,b.2⟩

theorem round (c : Bit) (g : Gate) (h : Held (run x 69537) (path c g (finish y)) j) :
    Write.Round x y (nextPacket c g j) (Quint.high j) := by
  obtain ⟨p,w,t,s⟩ := route c g (y:=finish y) h
  have f := Fifo.returns s
  rw [←run_add] at p
  rw [←run_add,←run_add] at f
  exact ⟨p,w,t,fun _ => ⟨Strike.pack (back c g) (finish y),_,h⟩,f⟩

theorem beginBlock (c : Bit) (g : Gate) (q : Bool)
    (h : Held x (load none c g y) (Closed.packet (Write.pair q))) :
    Write.Round x y (packet c (select g q (run x 69108 168))) (!q) := by
  have r := Write.receive (i:=Write.pair q) (y:=path c g (finish y)) h
  have f := round c g r
  rw [(fromPair c g _ _).1,(fromPair c g _ _).2] at f
  exact f

theorem shift (a : Bool) (c : Bit) (g : Gate) (v : Bit)
    (h : Held x (load (some a) c g y) (packet (some a) v)) :
    Write.Round x y (packet c v) v.isNone := by
  have r := East.round (direct:=false) (y:=path c g (finish y)) (launch a v) h
  rw [(layout a v _).1] at r
  have f := round c g r
  rw [preserve,(layout a v false).2] at f
  exact f

theorem renew (v : Bit) (h : Held x (Reference.load y) (packet none v)) :
    Write.Round x y (Closed.packet (Write.pair (v.getD false))) v.isNone := by
  have e : packet none v=Closed.packet (tailDigit v) := by rcases v with _|(_|_) <;> rfl
  rw [e] at h
  have r := Stem.terminal _ h
  have a : advance (tailDigit v) false=Write.pair (v.getD false) ∧
      Drain.empty (tailDigit v)=v.isNone := by rcases v with _|(_|_) <;> exact ⟨rfl,rfl⟩
  rw [a.1,a.2] at r
  exact ⟨r.contact,r.window,r.sparse,fun _ => Plate.regular h,r.next⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Block
