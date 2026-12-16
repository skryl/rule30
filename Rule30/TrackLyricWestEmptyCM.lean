import Rule30.TrackLyricWestEmpty
import Rule30.DoubleRelayBobbinTrackTwinSource
import Rule30.TwoCM

/-! On both fixed universal empty-tape compilers a single raw bit
suffices at command openings. The remaining authorization of the time
is explicit. The receiver never needs the command rank or the tape. -/
namespace Rule30.TrackLyric.West.Empty
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1300

def success (p : CTS.Program) (w : Word) :=
  ∃t,(∃k,opening p w k t) ∧ observe p ((Queue.code p).row w) t=true

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem forward (o : opening p w k t) (l : line p w k≠[]) :
    ∃v,opening p w (k+1) v := by
  have s : Queue.State (iterateSource CTS.next (CTS.initial p w) k)
      (Ruler.frame ((Queue.code p).row w) t) := ⟨3*k,o.full.1,o.arrival⟩
  obtain ⟨b,d,_,e,z,_⟩ := Queue.command s
  have f : false=b := by cases b with
    | false => rfl
    | true => exact False.elim (l (z.mp rfl))
  exact ⟨_,.next o ((e ..).mpr ⟨f,rfl⟩)⟩

theorem last (h : line p w k=[]) : ∃j t,opening p w j t ∧ line p w j=[] := by
  induction k with
  | zero => exact ⟨0,0,.start,h⟩
  | succ k ih =>
    by_cases b : line p w k=[]
    · exact ih b
    obtain ⟨t,o⟩ := Contact.opens (p:=p) (w:=w) (n:=k) b
    obtain ⟨v,u⟩ := forward o b
    exact ⟨k+1,v,u,h⟩

theorem faithful (g : produces p) (l : liveStart w) :
    success p w ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,⟨k,o⟩,b⟩
    exact ⟨k,(command g l o).mp b⟩
  rintro ⟨k,e⟩
  obtain ⟨j,t,o,b⟩ := last (p:=p) (w:=w) (k:=k) e
  exact ⟨t,⟨j,o⟩,(command g l o).mpr b⟩

theorem writes (P : Word) : produces (Shape.table P) :=
  ⟨Nat.succ_pos 11,Nat.succ_pos 11⟩

theorem starts {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (u : List α) :
    liveStart (Weave.input (a.input c u)) := by
  apply prep
  rw [←List.length_pos_iff,Alphabet.input_length]
  exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (a.size_pos c)) _

theorem eight (P v : Word) (l : v≠[]) :
    success (Shape.table P) (Weave.input v) ↔
    Halts CTS.next CTS.halted (CTS.initial (Shape.table P) (Weave.input v)) :=
  faithful (writes P) (prep l)

variable {m : Nat} (M : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    let X := Fixed.encoding.row (Fixed.input M s)
    (∃t,(∃k,Contact.Open 8 (Queue.data Fixed.source).length X k t) ∧
      run X t (ray Fixed.source t)=true) ↔ Halts (Two.step M) (Two.stopped M) s :=
  (faithful (writes Fixed.P)
    (starts (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input (Fixed.start (Universal.number M s))))).trans (Fixed.correct M s)

theorem twin :
    let X := Twin.Fixed.row M s
    (∃t,(∃k,Contact.Open 8 (Queue.data Twin.Fixed.program).length X k t) ∧
      run X t (ray Twin.Fixed.program t)=true) ↔ Halts (Two.step M) (Two.stopped M) s :=
  (faithful (writes Twin.Fixed.P)
    (starts (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial M s)))).trans (Twin.Fixed.correct M s)

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) :
    let X := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,(∃k,Contact.Open 8 (Queue.data Fixed.source).length X k t) ∧
      run X t (ray Fixed.source t)=true) ↔ Two.CM.Terminates p s :=
  (fixed (Two.CM.program p) (Two.CM.start p s)).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) :
    let X := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,(∃k,Contact.Open 8 (Queue.data Twin.Fixed.program).length X k t) ∧
      run X t (ray Twin.Fixed.program t)=true) ↔ Two.CM.Terminates p s :=
  (twin (Two.CM.program p) (Two.CM.start p s)).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

end Rule30.TrackLyric.West.Empty
