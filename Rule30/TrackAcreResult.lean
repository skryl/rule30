import Rule30.TrackAcreHandoff

/-! Timed controls on the ordinary four-site alarm. The shorter
Y tape is obtained by a diagnostic edit. The same altered future
also arises from an ordinary run with one different input bit. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound
open RelayGate
open DoubleRelay.Bobbin
set_option Elab.async false

def date (m : Nat) := Fold.error (count m)-275

theorem fires (w : Word) (h : TrackRibbon.Drain (TrackRibbon.burst (basis w))) :
    let x := code.row w
    (∀t<date w.length,¬alarmBit.fires (run x t)) ∧ alarmBit.fires (run x (date w.length)) := by
  have p := (TrackRibbon.drains h).2
  have r := (answer w).1 (by rw [p];rfl)
  refine ⟨?_,r.2.1⟩
  intro t l
  rw [alarmBit_iff,r.1 t l]
  exact ordinary _

theorem silent (w : Word) (h : TrackRibbon.Cycle (TrackRibbon.burst (basis w))) :
    ¬alarmBit.eventually (code.row w) := by
  have p := (TrackRibbon.loops h).2
  exact ((answer w).2 (by rw [p];rfl)).2.1

theorem after_cut (u v : Word) (h : TrackRibbon.Cycle (TrackRibbon.burst (basis (u++false::v)))) :
    ¬alarmBit.eventually (erased u v) ∧
    ¬alarmBit.eventually (replace (basis u) (basis v) (datum false) false) := by
  have p := silent _ h
  constructor
  · rintro ⟨t,r⟩
    rw [singleton,←run_add] at r
    exact p ⟨_,r⟩
  rintro ⟨t,r⟩
  apply p
  refine ⟨8+t,?_⟩
  rw [run_add,field,assembled]
  rw [splice,row] at r
  exact r

theorem delayed_deletion (u v : Word) (l : TrackRibbon.odd (TrackRibbon.burst (basis u))=true) :
    let x := install (basis (u++true::v)) false
    let y := replace (basis u) (basis v) (datum false) false
    let z := TrackRibbon.midway (short (basis u) (basis v))
    let t := clock u.length
    measure x y (volume u v) (u.length+1+v.length)=
      (Weave.input (TrackRibbon.burst (basis (u++true::v))),z.tape,(Code.pass z).tape) ∧
    run y (t-8)=erased u v ∧
    ∀r,run (erased u v) r=run (code.row (u++false::v)) (t+r) := by
  refine ⟨?_,convergence _ _,fun r => by rw [singleton,run_add]⟩
  have h := intervention (basis u) (basis v) (datum false) false l
  simp only [basis,List.length_map,total,row] at h
  rw [assembled]
  simp only [basis,volume]
  exact h

theorem demonstration (a b : Word) {d : Nat} (h : a.length+2+b.length=2^d) :
    let u := stem a
    let v := finish b
    let x := code.row (u++true::v)
    let y := code.row (u++false::v)
    let c := clock u.length
    let z := port (volume u v) u.length
    let t := date (u.length+1+v.length)
    let w := TrackRibbon.input (basis (u++true::v)) false
    Halts CTS.next CTS.halted (TrackRibbon.source w) ∧
    ¬Halts CTS.next CTS.halted (TrackRibbon.midway (short (basis u) (basis v))) ∧
    (∀j<t,¬alarmBit.fires (run x j)) ∧ alarmBit.fires (run x t) ∧
    ¬alarmBit.eventually y ∧
    run y c=Recurrent.toggle (run x c) z ∧
    ¬alarmBit.eventually (Recurrent.toggle (run x c) z) ∧
    ¬alarmBit.eventually (replace (basis u) (basis v) (datum false) false) := by
  have e := verdicts a b h
  have f := fires _ (drain a b h)
  have p := silent _ (cycle a b)
  have g := after_cut (stem a) (finish b) (cycle a b)
  rw [exampleWord,List.length_append,List.length_cons,
    show (stem a).length+((finish b).length+1)=(stem a).length+1+(finish b).length by omega] at f
  exact ⟨e.1,e.2.2,f.1,f.2,p,(singleton _ _).symm,g.1,g.2⟩

end Rule30.TrackAcre
