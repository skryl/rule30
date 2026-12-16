import Rule30.TagRelayApexLampPeriod

/-! A fixed terminal station with no upper time bound. The requested
lead controls how many generated copies have already been emitted
before the receiver starts. The inverse seed may depend on this
lead and on the tag input. It never depends on future losses. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Wire
open HiddenTile.Fir (view view_run)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Birch (Returns Exterior)
open ForwardLoom.Beam (cap)
open Serial (Edits)
set_option Elab.async false

def seed (last : Nat) (i : Nibble) : Row :=
  view (ForwardLoom.Beam.source (view (Beam.board i) 32) (Beam.width last+32) 1) (-32)

def origin (last : Nat) : Int := 42512-↑(Beam.delay last)
def sent (last : Nat) (i : Nibble) (j : Nat) :=
  run (seed last i) (Live.callAt j) (origin last)
def received (last : Nat) (i : Nibble) := Line.feed (run (seed last i)) (Beam.delay last)
def lost (last : Nat) (i : Nibble) := Line.drop (run (seed last i)) (Beam.delay last)

theorem prepared (last : Nat) (i : Nibble) :
    run (seed last i) (Beam.delay last)=Beam.board i ∧ cap (seed last i) (42-↑(Beam.delay last)) := by
  have h : ForwardLoom.Beam.Bounded (view (Beam.board i) 32) := by
    intro k l
    rw [view,Beam.clear _ _ (by omega)]
  obtain ⟨a,b⟩ := ForwardLoom.Beam.arrives h (Beam.width last+32) 1
  constructor
  · funext j
    rw [seed,view_run,Beam.delay,Beam.distance,a,view,view]
    exact congrArg (Beam.board i) (show (32:Int)+(-32+j)=j by omega)
  intro k p
  rw [seed,view]
  exact b _ (by unfold Beam.delay Beam.distance at p;omega)

/-- Here the bound on the copied cone can be enlarged at will
because the whole intended row arrives at the final station. -/
theorem link (last : Nat) (i : Nibble) (w : Nat) :
    Line.Link (run (Beam.board i)) (run (seed last i)) (Beam.delay last) w := by
  constructor
  · intro t
    rw [show (42:Int)+↑t-↑(Beam.delay last)=42-↑(Beam.delay last)+↑t by omega]
    exact (prepared last i).2.later _
  · intro t _ _ j _
    rw [run_add,(prepared last i).1]
  intro t
  rw [run_add]

theorem earlier (last : Nat) (i : Nibble) (t : Nat) (l : t≤Beam.width last) :
    run (seed last i) t (origin last)=run (Beam.board i) t 42512 := by
  have h := (prepared last i).2.send (Beam.width last+32) 1 t (origin last)
    (by unfold origin;omega)
  change run _ (t+Beam.delay last) (origin last+↑(Beam.delay last))=_ at h
  rw [Nat.add_comm,run_add,(prepared last i).1,origin,Int.sub_add_cancel] at h
  exact h.symm

theorem returns (last : Nat) (i : Nibble) :
    Returns (view (seed last i) (-1)) (Beam.delay last+662650) 2709795 := by
  intro j l
  have h := Beam.returns i j l
  rw [view_run,view_run] at h
  rw [view_run,view_run,Nat.add_assoc,run_add _ (Beam.delay last),run_add _ (Beam.delay last),
    (prepared last i).1]
  exact h

theorem exterior (last : Nat) (i : Nibble) :
    ∃a p,0<p ∧ a+p≤2^(2*(Beam.delay last+662650+2709795)) ∧
      Exterior (view (seed last i) (-1)) a p :=
  (returns last i).exterior (by decide)

variable {last k : Nat}

theorem channel (i : Nibble) (n : Nat) (l : Live.callAt n≤Beam.width last) :
    sent last i n=Line.pin (run (seed last i)) (Beam.delay last) n := by
  rw [sent,earlier _ _ _ l,Line.pin,run_add,(prepared last i).1]

theorem payload (i : Nibble) (l : k≤last) :
    Live.callAt (5*k+8)<Beam.delay last ∧
    Retry.block (sent last i) (k+1)=Retry.block (Line.pin (run (seed last i)) (Beam.delay last)) (k+1) ∧
    Retry.block (sent last i) (k+1)=if Retry.Live.result i then Retry.flag else Retry.data false := by
  have p := Beam.stored _ _ l
  have a (n : Nat) (z : n≤5*k+8) :=
    channel (last:=last) i n (by have c := p.1;unfold Live.callAt Retry.tick at *;omega)
  have q := (link last i (Beam.width last)).packet (Beam.normal i) k p.1
  refine ⟨Nat.lt_of_le_of_lt p.1 p.2.2,?_⟩
  have z : Retry.block (sent last i) (k+1)=
      Retry.block (Line.pin (run (seed last i)) (Beam.delay last)) (k+1) := by
    rw [Retry.block,Retry.block,a _ (by omega),a _ (by omega),a _ (by omega),a _ (by omega)]
  exact ⟨z,z.trans (q.1.trans q.2)⟩

theorem all_ticks (last : Nat) (i : Nibble) (dense : Bool) (t : Nat) :
    Beacon.Long.test Beacon.Long.count dense (seed last i) t ↔
      Retry.Live.Halts i ∧ ∃k,t=Beam.delay last+Live.showAt k := by
  rw [←ordinary,←Retry.Live.correct]
  exact (link last i (t+147852)).ordinary (Beam.normal i) _ _ (by omega)

theorem accepts (last : Nat) (i : Nibble) {e : Edits} (l : Retry.Erasures e)
    (dense : Bool) (t : Nat) :
    test (received last i e) dense t ↔ Retry.Live.Halts i ∧ e 0=none ∧
      ∃k,t=Beam.delay last+Live.showAt k ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
  rw [←Retry.Live.correct]
  exact (link last i (t+147852)).accepts (Beam.normal i) l _ _ (by omega)

end Rule30.TagRelay.Apex.Pin.Lamp.Wire
