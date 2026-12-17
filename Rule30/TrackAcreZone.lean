import Rule30.TrackAcreEdge

/-! Swapping a whole band is a separate diagnostic. At tick 283
its east edge is the optional Y1. Its west edge lies strictly above
the next group's optional Y1, if there is one. -/
namespace Rule30.TrackAcre
open Watched.Control.Seven.Edge.Sound.RelayGate
open TrackRibbon (Group useful focus)
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (load)
open Rule30.Two.Feedback.Five.Dwell (separate)
set_option Elab.async false

private theorem separated {u v : Word} {i : Nat} (l : u.length=start (i+1))
    (m : v.length=start (i+1)) (y : Row) (k : Int) (d : k≤origin (i+1)+54) :
    load (Fold.stream u) (load (zero (5*wait (i+1))) y) k=
    load (Fold.stream v) (load (zero (5*wait (i+1))) y) k := by
  have p := pause (i+1)
  have h : 939+711*(5*start (i+1))≤57*(5*index (i+1)-1) :=
    (margin _).resolve_left (by rw [start];omega)
  let g := 5*wait (i+1)-1
  have t : 5*wait (i+1)=g+1 := by unfold g;omega
  have a : (Fold.stream u).length=(Fold.stream v).length := by rw [Fold.width,Fold.width,l,m]
  have b : 939+711*(Fold.stream u).length≤57*((Fold.stream u).length+g) := by
    rw [Fold.width,l];omega
  have c : k < -57*↑((Fold.stream u).length+g:Nat) := by
    rw [Fold.width,l]
    unfold origin at d
    omega
  rw [t,zeros,Rule30.Two.Feedback.Five.Dwell.append]
  exact separate a b (load (zero 1) y) k c

private theorem west (u v : List Group) (g q : Group) (b : Bool)
    (k : Int) (l : k≤origin (u.length+1)+54) :
    focus (row u (q::v) g b false) (total u (q::v)) 0 k=
    focus (row u (q::v) g b true) (total u (q::v)) 0 k := by
  let front (a : Bool) := early 0 ((u++[set g a]).map useful)
  let last := useful q::true::(early (u.length+1+1) (v.map useful) ++ tail (groups u (q::v) g false) b)
  have e (a : Bool) : word (groups u (q::v) g a) b=
      front a ++ zero (wait (u.length+1)) ++ last := by
    have z := split (u++[set g a]) v q b
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at z
    unfold front last
    rw [←terminal u (q::v) g b a]
    simpa only [groups,List.append_assoc] using z
  have h (a : Bool) : (front a).length=start (u.length+1) := by
    have r := width ((u++[set g a]).map useful) 0
    rw [start,Nat.zero_add,List.length_map,List.length_append,List.length_singleton,Nat.zero_add] at r
    exact r
  let y := load (Fold.stream last ++ [true])
    (Watched.Control.Seven.Edge.Sound.RelayGate.release.load (answer 196 (Fold.total (total u (q::v)))))
  have p (a : Bool) :
      focus (row u (q::v) g b a) (total u (q::v)) 0 k=
      load (Fold.stream (front a)) (load (zero (5*wait (u.length+1))) y) k := by
    let w := word (groups u (q::v) g a) b
    have z := TrackRibbon.initial w
    unfold TrackRibbon.pending w at z
    rw [size,amount] at z
    have m : k<0 := by
      unfold origin at l
      have := gap (u.length+1)
      omega
    have s := z.base k m
    have f : Fold.stream w ++ [true]=Fold.stream (front a) ++
        (zero (5*wait (u.length+1)) ++ (Fold.stream last ++ [true])) := by
      unfold w
      rw [e,←idle];simp [Fold.stream,List.flatMap_append]
    rw [f,Rule30.Two.Feedback.Five.Dwell.append,Rule30.Two.Feedback.Five.Dwell.append] at s
    exact s
  rw [p,p,separated (h false) (h true) y k l]

theorem before_west (u v : List Group) (g q : Group) (b : Bool) (k : Int)
    (l : k≤site (total u (q::v)) (u.length+1)+1) :
    run (row u (q::v) g b false) 275 k=run (row u (q::v) g b true) 275 k := by
  rw [show 275=274+1 by rfl,run_add,run_add]
  apply light_cone
  intro i _ a
  let p := Fold.address (total u (q::v)) 0+1
  have h : i-p≤origin (u.length+1)+54 := by
    unfold site at l
    unfold p origin
    omega
  have r := west u v g q b (i-p) h
  unfold focus at r
  rw [show i-p- -p=i by omega] at r
  exact r

theorem after_west (u v : List Group) (g q : Group) (b : Bool) (k : Int)
    (l : k≤stop (total u (q::v)) (u.length+1)) :
    run (row u (q::v) g b false) 283 k=run (row u (q::v) g b true) 283 k := by
  rw [show 283=274+9 by rfl,run_add,run_add]
  apply light_cone
  intro i _ a
  let p := Fold.address (total u (q::v)) 0+1
  have h : i-p≤origin (u.length+1)+54 := by
    unfold stop sensor site at l
    unfold p origin
    omega
  have r := west u v g q b (i-p) h
  unfold focus at r
  rw [show i-p- -p=i by omega] at r
  exact r

def lower (u v : List Group) : Int := if v=[] then -283 else stop (total u v) (u.length+1)

theorem isolated (u v : List Group) (g : Group) (b : Bool) :
    let x := run (row u v g b true) 283
    let y := run (row u v g b false) 283
    let z := stop (total u v) u.length
    x z=true ∧ y z=false ∧ (∀k,k≤lower u v ∨ z<k → y k=x k) := by
  have r (d : Bool) :
      run (row u v g b d) 283 (stop (total u v) u.length)=d := by
    have q := arrives u v (set g d) b
    simp only [Prod.mk.injEq] at q
    have p := q.2.2.1
    rw [←amount u v g d]
    exact p
  refine ⟨r true,r false,?_⟩
  intro k h
  rcases h with l|l
  · cases v with
    | nil => exact same_west _ _ _ _ _ _ l
    | cons q v => exact after_west _ _ _ _ _ _ l
  apply (front u v g b 283).2
  unfold stop sensor at l;omega

end Rule30.TrackAcre
