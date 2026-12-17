import Rule30.TrackAcreSigned

/-! An unbounded family in which deleting a single generated Y1
changes the halting behavior of the eight-rule source itself.
An arbitrary sequence of ordinary tiles can precede the deletion. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open TrackRibbon (Group useful burst program stock odd Drain Cycle)
open DoubleRelay.Bobbin
set_option Elab.async false

def stem (a : Word) := stock a ++ [false]
def finish (b : Word) := true::false::true::stock b
def exampleWord (a b : Word) (d : Bool) := stem a ++ d::finish b

theorem digits (u : Word) : (basis u).map useful=u := by
  simp [basis,List.map_map,Function.comp_def,datum,useful]

theorem blocks (u : Word) : burst (basis u)=TrackRibbon.issued u := by rw [burst,digits];rfl

theorem stem_width (a : Word) : (burst (basis (stem a))).length=4*a.length+1 := by
  rw [stem,blocks,TrackRibbon.issued,List.flatMap_append,List.length_append]
  exact congrArg (· +1) (TrackRibbon.stock_width a)

theorem finish_width (b : Word) : (burst (basis (finish b))).length=4*b.length+5 := by
  rw [finish,blocks]
  change (true::true::false::true::true::TrackRibbon.issued (stock b)).length=_
  simp only [List.length_cons,TrackRibbon.stock_width]

theorem stem_odd (a : Word) : odd (burst (basis (stem a)))=true := by
  rw [odd,stem_width];exact decide_eq_true (by omega)

theorem assembled (u v : Word) (d : Bool) :
    basis (u++d::v)=groups (basis u) (basis v) (datum false) d := by
  rw [basis,List.map_append,List.map_cons]
  rfl

theorem drain (a b : Word) {d : Nat} (h : a.length+2+b.length=2^d) :
    Drain (burst (basis (exampleWord a b true))) := by
  refine ⟨d+1,?_⟩
  rw [exampleWord,assembled,expand,List.length_append,List.length_append,stem_width,
    finish_width,show (Track.emit program true).length=2 by rfl,Nat.pow_succ,Nat.pow_succ,←h]
  omega

theorem split_gap (a b : Word) : exampleWord a b false=TrackRibbon.gap (a++[false]) b := by
  rw [exampleWord,stem,finish,TrackRibbon.gap]
  unfold stock
  rw [List.flatMap_append,List.append_assoc,
    List.append_assoc]
  rfl

theorem cycle (a b : Word) : Cycle (burst (basis (exampleWord a b false))) := by
  rw [blocks,split_gap]
  exact TrackRibbon.gap_loop _ _

theorem shortened_cycle (a b : Word) :
    Cycle (short (basis (stem a)) (basis (finish b))) := by
  have c := cycle a b
  rw [exampleWord,assembled,expand,List.append_assoc] at c
  obtain ⟨k,l,p⟩ := c
  refine ⟨k,?_,?_⟩
  · rw [short]
    change (burst (basis (stem a)) ++ false::burst (basis (finish b))).length=_ at l
    simpa only [List.length_append,List.length_cons] using l
  intro i r
  have q := p i r
  have h := unselected (burst (basis (stem a))) (burst (basis (finish b))) true false (stem_odd a)
  have e := congrArg (fun v : Word => v[2*i+1]?) h
  dsimp only at e
  rw [Track.thin_at,Track.thin_at,show 2*(2*i+1)=4*i+2 by omega] at e
  exact e.trans q

theorem verdicts (a b : Word) {d : Nat} (h : a.length+2+b.length=2^d) :
    Halts CTS.next CTS.halted (TrackRibbon.source
      (TrackRibbon.input (basis (exampleWord a b true)) false)) ∧
    ¬Halts CTS.next CTS.halted (TrackRibbon.source
      (TrackRibbon.input (basis (exampleWord a b false)) false)) ∧
    ¬Halts CTS.next CTS.halted (TrackRibbon.midway
      (short (basis (stem a)) (basis (finish b)))) := by
  have y := drain a b h
  have n := cycle a b
  rw [TrackRibbon.criterion _ _ (Or.inl y),TrackRibbon.criterion _ _ (Or.inr n)]
  exact ⟨(TrackRibbon.drains y).2,by rw [(TrackRibbon.loops n).2];decide,
    TrackRibbon.no_drain (shortened_cycle a b)⟩

end Rule30.TrackAcre
