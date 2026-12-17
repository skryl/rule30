import Rule30.TrackAcreFamily

/-! The whole-band difference contracts to a singleton at delivery.
A toggle there and the earlier band replacement have identical
entire rows for the rest of the computation. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Watched.Control.Seven.Edge.Sound.RelayGate
open TrackRibbon (odd burst)
set_option Elab.async false

def volume (u v : Word) := count (u.length+1+v.length)
def erased (u v : Word) :=
  Recurrent.toggle (run (code.row (u++true::v)) (clock u.length)) (port (volume u v) u.length)

theorem clock_date (i : Nat) : 275+clock i=issue i := by
  have a := (time i).2
  unfold clock;omega

theorem singleton (u v : Word) :
    erased u v=run (code.row (u++false::v)) (clock u.length) := by
  rw [erased,field,field,clock_date,assembled,assembled]
  have r := switched (basis u) (basis v) (datum false) false
  simp only [row,total,basis,List.length_map] at r
  simp only [basis,volume]
  exact r.symm

theorem convergence (u v : Word) :
    run (replace (basis u) (basis v) (datum false) false) (clock u.length-8)=erased u v := by
  rw [splice,singleton,field,assembled,row,←run_add]
  have t := (ordered u.length).1
  rw [show 283+(clock u.length-8)=275+clock u.length by omega]

theorem later_rows (u v : Word) (t : Nat) (l : clock u.length≤t) :
    run (erased u v) (t-clock u.length)=run (code.row (u++false::v)) t := by
  rw [singleton,←run_add,Nat.add_sub_of_le l]

theorem command (u v : Word) (a : Bool) :
    let x := code.row (u++a::v)
    let c := clock u.length
    let z := port (volume u v) u.length
    let p := odd (burst (basis u))
    (run x c z,run x c (z+5),run x (c+3) (z+2),run x (c+3) z,run x (c+6) (z+1))=
      (a,p,!a && !p,a,!(p ^^ a)) := by
  have f := (launch (basis u) (basis v) (datum a) false).read
  rw [TrackRibbon.sample,TrackRibbon.shown] at f
  simp only [Prod.mk.injEq,basis,List.length_append,List.length_map,List.length_cons,
    show u.length+(v.length+1)=u.length+1+v.length by omega] at f
  obtain ⟨r,s,_,_,_,_,g,q,h⟩ := f
  unfold TrackRibbon.focus at r s
  rw [TrackRibbon.raw] at g q h
  rw [show ∀z : Int,-1- -(z+1)=z by intro;omega] at r
  rw [show ∀z : Int,4- -(z+1)=z+5 by intro;omega] at s
  rw [show ∀z : Int,z+1+1=z+2 by intro;omega] at g
  rw [show ∀z : Int,z+1+ -1=z by intro;omega] at q
  rw [Int.add_zero] at h
  dsimp only [volume]
  rw [field,field,field,←Nat.add_assoc,←Nat.add_assoc,clock_date]
  simp only [Prod.mk.injEq,basis,List.map_append,List.map_cons]
  exact ⟨r,s,g,q,h⟩

/-- The next group containing a zero has its own unmodified
literal. The original state skips that zero. The changed state
now emits X0, even though the literal remains zero. -/
theorem next_zero (u v : Word) (l : odd (burst (basis u))=true) :
    let x := code.row (u++true::true::false::v)
    let y := erased u (true::false::v)
    let c := clock (u.length+2)
    let z := port (volume u (true::false::v)) (u.length+2)
    let r := c-clock u.length
    (run x c z,run x (c+3) (z+2),run y r z,run y (r+3) (z+2))=(false,false,false,true) := by
  have result (a : Bool) :
      let x := code.row (u++a::true::false::v)
      let c := clock (u.length+2)
      let z := port (volume u (true::false::v)) (u.length+2)
      run x c z=false ∧ run x (c+3) (z+2)=(!a) := by
    have h := command (u++[a,true]) v false
    have p : odd (burst (basis (u++[a,true])))=a := by
      rw [blocks,TrackRibbon.issued,List.flatMap_append,odd,List.length_append]
      rw [blocks,TrackRibbon.issued,odd,decide_eq_true_eq] at l
      cases a
      · rw [show ([false,true].flatMap (Track.emit TrackRibbon.program)).length=3 by rfl]
        exact decide_eq_false (by omega)
      rw [show ([true,true].flatMap (Track.emit TrackRibbon.program)).length=4 by rfl]
      exact decide_eq_true (by omega)
    simp only [Prod.mk.injEq,p,List.append_assoc,List.cons_append,List.nil_append,
      List.length_append,List.length_cons,List.length_nil,volume,
      show u.length+2+1+v.length=u.length+1+(v.length+1+1) by omega] at h ⊢
    exact ⟨h.1,h.2.2.1⟩
  dsimp only
  have d := (ordered u.length).2
  have e := (ordered (u.length+1)).2
  change clock (u.length+1)+6<clock (u.length+2) at e
  have a : clock u.length≤clock (u.length+2) := by omega
  rw [later_rows _ _ _ a,
    show clock (u.length+2)-clock u.length+3=clock (u.length+2)+3-clock u.length by omega,
    later_rows _ _ _ (by omega)]
  simp only [Prod.mk.injEq]
  exact ⟨(result true).1,(result true).2,(result false).1,(result false).2⟩

end Rule30.TrackAcre
