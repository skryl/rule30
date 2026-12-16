import Rule30.PentaTollEastStrikeGridFifoBlockControl

/-! A first live bit chooses when to read the second. Both answers
coexist in one packet. The fifth packet denotes no transaction.
The early and late branches share the same physical commands. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Block (Bit packet)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 650

def earlyCard : Station.Card :=
  ⟨.high,fun p => if p.1 then 0 else if p.2 then 2 else 3,false⟩

def lateCard : Station.Card :=
  ⟨.high,fun p => if p.1 then (if p.2 then 1 else 2) else if p.2 then 0 else 3,false⟩

def back : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ Memory.runOps [0,0,2,4,4,1,3,5]

def path (y : Row) := Plate.strip (Strike.pack back y)
def early (y : Row) := East.circuit false earlyCard.slot
  (Write.path (false,Admission.allow) (finish y))
def late (y : Row) := East.circuit false lateCard.slot (path (finish y))
def release := Block.load (some false) none Admission.allow

def buffer (a : Bit) (u : Bool) : Quint.Label :=
  match a with
  | none => 0
  | some false => Closed.packet (Closed.initial u)
  | some true => 1

def second (a : Bit) (u v : Bool) : Bit := a.map fun b => if b then v else u

def front (a : Bit) (u : Bool) : Quint.Label :=
  match a with
  | none => 1
  | some false => East.emit false u
  | some true => 3

def rear (a : Bit) (u v : Bool) : Quint.Label :=
  match a with
  | none => 1
  | some false => Stem.label u
  | some true => East.emit false v

def landing (j : Quint.Label) : Quint.Label := [4,0,1,3,2][j.val]!

theorem length : Strike.elapsed back=311336 := by decide +kernel

theorem phase (j : Quint.Label) :
    Strike.execute back (Memory.start (Drain.secondPhase j))=finalPhase (landing j) :=
  by decide +revert +kernel

theorem outputs (a : Bit) (u v : Bool) :
    Write.nextPacket (false,Admission.allow) (front a u)=buffer a u ∧
    landing (rear a u v)=packet a (second a u v) ∧
    Quint.high (front a u)=a.isNone ∧ Quint.high (rear a u v)=a.isNone := by
  cases a with
  | none => decide +revert +kernel
  | some b => decide +revert +kernel

variable {x y : Row} {n : Nat} {j : Quint.Label}

theorem earlyPins (h : Pins x n y) : Pins (early x) (524288+n) (early y) := by
  have r := East.supplyPins (direct:=false) earlyCard.slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins (Write.back (false,Admission.allow)) (finishPins h)))))
  rw [Drain.lengths.1,Write.length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem latePins (h : Pins x n y) : Pins (late x) (524288+n) (late y) := by
  have r := East.supplyPins (direct:=false) lateCard.slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins back (finishPins h)))))
  rw [Drain.lengths.1,length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem ordinary (c : Station.Card) (m : c.mode=.high) (l : c.bit=false) (p : Bool × Bool) :
    Carries c.slot (Station.Mode.high.addr p) (c.dest p) := by
  rw [←m]
  intro x y h
  exact Station.Card.ordinary (c:=c) (p:=p) (by rw [m,l];rfl) h

theorem firstRead (a : Bit) (h : Held x (East.circuit false earlyCard.slot y) (packet none a)) :
    Held (run x 69537) y (front a (run x 69108 168)) := by
  rcases a with _|(_|_)
  · exact East.round (direct:=false) (y:=y) (ordinary earlyCard rfl rfl (false,false)) h
  · obtain ⟨_,_,e,r⟩ := East.reading (direct:=false) (y:=y)
      (ordinary earlyCard rfl rfl (false,true)) h
    rw [←e] at r
    exact r
  exact East.round (direct:=false) (y:=y) (ordinary earlyCard rfl rfl (true,true)) h

theorem lastRead (a : Bit) (u : Bool)
    (h : Held x (East.circuit false lateCard.slot y) (buffer a u)) :
    Held (run x 69537) y (rear a u (run x 69108 168)) := by
  rcases a with _|(_|_)
  · exact East.round (direct:=false) (y:=y) (ordinary lateCard rfl rfl (false,false)) h
  · cases u
    · exact East.round (direct:=false) (y:=y) (ordinary lateCard rfl rfl (false,true)) h
    exact East.round (direct:=false) (y:=y) (ordinary lateCard rfl rfl (true,true)) h
  obtain ⟨_,_,e,r⟩ := East.reading (direct:=false) (y:=y)
    (ordinary lateCard rfl rfl (true,false)) h
  rw [←e] at r
  exact r

theorem route (h : Held x (path y) j) :
    run x 19 (-8)=Quint.high j ∧ Window x (Quint.high j) ∧ Sparse.Zone x (Quint.high j) ∧
    Holly.Held (run x 439462) y (finalPhase (landing j)) := by
  let z := Strike.pack back y
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker z))) j := h
  have a : Memory.Launch x (Strike.pack Drain.front (marker z)) (Quint.phase j) :=
    ⟨by decide,f.launch⟩
  have v := Memory.train (cs:=Drain.front) (y:=marker z) a
  have s := Sparse.train (cs:=Drain.front) (y:=marker z) a
  rw [Drain.lengths.1,(Drain.phases j).1] at v s
  have w : Memory.Launch (run x 113211) (Strike.pack back y) (Drain.secondPhase j) :=
    Memory.second (y:=z) v.2
  have b := Memory.train (cs:=back) (y:=y) w
  have t := Sparse.train (cs:=back) (y:=y) w
  rw [length,(Drain.phases j).2.1,phase,←run_add,←run_add] at b
  rw [length,←run_add] at t
  exact ⟨f.pulse,⟨v.1,Quint.high j,id,b.1⟩,⟨s,_,t⟩,b.2⟩

theorem arm (a : Bit) (h : Held x (early y) (packet none a)) :
    Write.Round x y (buffer a (run x 69108 168)) a.isNone := by
  have r := firstRead a (y:=Write.path (false,Admission.allow) (finish y)) h
  obtain ⟨p,w,t,s⟩ := Write.route (false,Admission.allow) (y:=finish y) r
  have f := Fifo.returns s
  rw [(outputs a _ false).2.2.1] at p w t
  rw [←run_add] at p
  rw [←run_add,←run_add,(outputs a _ false).1] at f
  exact ⟨p,w,t,fun _ => ⟨Strike.pack (Write.back (false,Admission.allow)) (finish y),_,r⟩,f⟩

theorem collect (a : Bit) (u : Bool) (h : Held x (late y) (buffer a u)) :
    Write.Round x y (packet a (second a u (run x 69108 168))) a.isNone := by
  have r := lastRead a u (y:=path (finish y)) h
  obtain ⟨p,w,t,s⟩ := route (y:=finish y) r
  have f := Fifo.returns s
  rw [(outputs a u _).2.2.2] at p w t
  rw [←run_add] at p
  rw [←run_add,←run_add,(outputs a u _).2.1] at f
  exact ⟨p,w,t,fun _ => ⟨Strike.pack back (finish y),_,r⟩,f⟩

/-- A report card usually uses four addressed inputs. Its fifth
packet shares its command headers with the high card. The decoder
on this otherwise unused input chooses the same exit as packet 3. -/
theorem fifth : Carries (Block.card false).slot 4 0 := by
  intro x y h
  let c := Block.card false
  have v := Station.Mode.header (m:=.high) (p:=(true,true)) (y:=c.endTape y) h
  have a := Splice.Signal.mapRun (f:=c.map)
    (y:=Gate.tail (skew (skew (skew y)))) v.2.2
  have e : c.map (Station.Mode.high.image (true,true))=0 := by decide +kernel
  rw [e,Toll.frame] at a
  have q := triple (Gate.waitFor a)
  rw [more,more,Toll.frame,more] at q
  exact q

theorem releaseLaunch (a : Bit) (u v : Bool) :
    Carries (Block.card false).slot (packet a (second a u v))
      ((Block.card false).dest (Block.args false (second a u v))) := by
  rcases a with _|(_|_)
  · exact Block.launch false none
  · exact Block.launch false (some u)
  cases v
  · exact fifth
  intro x y h
  exact Station.Card.ordinary (c:=Block.card false) (p:=(true,false)) rfl h

theorem pop (a : Bit) (u v : Bool) (h : Held x (release y) (packet a (second a u v))) :
    Write.Round x y (packet none (second a u v)) a.isNone := by
  have r := East.round (direct:=false) (y:=Block.path none Admission.allow (finish y))
    (releaseLaunch a u v) h
  rw [(Block.layout false _ _).1] at r
  have f := Block.round none Admission.allow r
  have e : (second a u v).isNone=a.isNone := by rcases a with _|(_|_) <;> rfl
  rw [Block.preserve,(Block.layout false _ false).2,e] at f
  exact f

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
