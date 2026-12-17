import Rule30.TrackRibbonControl
import Rule30.TrackRibbonTiles

/-! The same apparatus has a halting and a looping control differing
in one source bit. Removing just one generated Y1 instead changes
the true source continuation to a loop and suppresses the alarm. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound
open RelayGate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 3000

def lowLead (c : Bool) : Group := (false,false,false,c)

theorem after_removal (gs : List Group) {v : Word} (l : gs.map useful=true::stock v) :
    Cycle (true::burst gs) := by
  have h : true::burst gs=true::true::true::issued (stock v) := by
    rw [burst,l];rfl
  rw [h]
  refine ⟨v.length,?_,?_⟩
  · simp only [List.length_cons,stock_width]
  intro i k
  cases i with
  | zero => rfl
  | succ i =>
    rw [show 4*(i+1)+2=4*i+3+1+1+1 by omega]
    exact opening v i (by omega)

theorem no_drain {v : Word} (h : Cycle v) : ¬Halts CTS.next CTS.halted (midway v) := by
  have d : midway v=Code.pass (Weave.start (Track.machine program).compile (false,v)) := by
    rw [Weave.first]
    unfold midway Weave.pivot
    rw [←TrackKiln.middle program v]
    rfl
  let c := Weave.start (Track.machine program).compile (false,v)
  rintro ⟨j,e⟩
  apply (loops h).1
  refine ⟨c.tape.length+j,?_⟩
  rw [Code.plus,Code.cycle]
  rw [d] at e
  exact e

theorem controls (gs : List Group) (b c : Bool) {v : Word} {d : Nat}
    (l : gs.map useful=true::stock v) (k : v.length+1=2^d) :
    let w := input (lead c::gs) b
    let u := input (lowLead c::gs) b
    let x := install w
    let y := install u
    let n := amount gs
    let t := Fold.letter 4
    let z := Fold.address n 4
    run y t=Recurrent.toggle (run x t) z ∧
    Halts CTS.next CTS.halted (source w) ∧
    ¬Halts CTS.next CTS.halted (source u) ∧
    Break x (Fold.error n) ∧ ¬alarmBit.eventually y ∧
    ¬alarmBit.eventually (edited x n 4) ∧
    ¬Halts CTS.next CTS.halted (midway (true::burst gs)) := by
  have a : (lead c::gs).map useful=stock (true::v) := by rw [List.map_cons,l];rfl
  have e : (lowLead c::gs).map useful=gap [] v := by rw [List.map_cons,l];rfl
  have yes := date (lead c::gs) b a (d:=d) k
  have no := silent (lowLead c::gs) b e
  have f := (literal [] gs false false true c b).2
  dsimp only [List.nil_append,List.length_nil] at f
  rw [size,List.length_cons,show 2*(4*(gs.length+1)+1)=amount gs by unfold amount;omega] at f
  refine ⟨f,yes.2,no.2.2,yes.1,no.2.1,?_,no_drain (after_removal gs l)⟩
  exact fun r => (isolated gs b c).2.2.mp r ⟨_,yes.1.first.1⟩

theorem matched (gs : List Group) (b c : Bool) {v : Word} {d : Nat}
    (l : gs.map useful=true::stock v) (k : v.length+1=2^d) :
    let x := install (input (lead c::gs) b)
    let n := amount gs
    (∀t<Fold.error n,¬alarmBit.fires (run x t)) ∧
    alarmBit.fires (run x (Fold.error n)) ∧
    (∀t,¬alarmBit.fires (run (install (input (lowLead c::gs) b)) t)) ∧
    (∀t,¬alarmBit.fires (run (edited x n 4) t)) := by
  have r := controls gs b c l k
  obtain ⟨_,_,_,q,u,h,_⟩ := r
  exact ⟨q.first.2,q.first.1,fun t e => u ⟨t,e⟩,fun t e => h ⟨t,e⟩⟩

end Rule30.TrackRibbon
