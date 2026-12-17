import Rule30.TrackAcreTransit

/-! The two inputs differ in a single selected bit. At every tick
the eastmost affected cell travels on its own data line. At the
command date the two entire rows differ at this cell alone. -/
namespace Rule30.TrackAcre
open Watched.Control.Seven.Edge.Sound.RelayGate
open HiddenTile.Ivy.Fifo (Word)
open TrackRibbon (Group useful)
set_option Elab.async false


def set (g : Group) (a : Bool) : Group := (g.1,g.2.1,a,g.2.2.2)
def groups (u v : List Group) (g : Group) (a : Bool) := u++set g a::v
def total (u v : List Group) := count (u.length+1+v.length)
def row (u v : List Group) (g : Group) (b a : Bool) := install (groups u v g a) b

theorem amount (u v : List Group) (g : Group) (a : Bool) :
    count (groups u v g a).length=total u v := by
  rw [groups,List.length_append,List.length_cons,total];congr 1;omega

theorem terminal (u v : List Group) (g : Group) (b a : Bool) :
    tail (groups u v g a) b=tail (groups u v g false) b := by
  simp [groups,tail,List.flatMap_append,rest,set]

theorem sequence (u v : List Group) (g : Group) (b a : Bool) :
    word (groups u v g a) b=early 0 (u.map useful) ++ zero (wait u.length) ++
      a::true::(early (u.length+1) (v.map useful) ++ tail (groups u v g false) b) := by
  rw [←terminal u v g b a]
  exact split u v (set g a) b

theorem switched (u v : List Group) (g : Group) (b : Bool) :
    let i := u.length
    run (row u v g b false) (issue i)=
      Recurrent.toggle (run (row u v g b true) (issue i)) (port (total u v) i) := by
  let l := early 0 (u.map useful) ++ zero (wait u.length)
  let r := true::(early (u.length+1) (v.map useful) ++ tail (groups u v g false) b)
  have m : l.length=index u.length := by
    have h := width (u.map useful) 0
    rw [start,Nat.zero_add,List.length_map,Nat.zero_add] at h
    unfold l
    rw [List.length_append,h,zero,List.length_replicate,(pause _).2]
  have t (a : Bool) : word (groups u v g a) b=l++a::r := sequence _ _ _ _ _
  have f := Penta.Parity.launch l r true
  rw [Bool.not_true,←t,←t,m,size,amount] at f
  exact f

theorem front (u v : List Group) (g : Group) (b : Bool) (t : Nat) :
    Rightmost (run (row u v g b false) t) (run (row u v g b true) t)
      (site (total u v) u.length-274+t) := by
  let x := row u v g b false
  let y := row u v g b true
  have z : Rightmost (run x (issue u.length)) (run y (issue u.length)) (port (total u v) u.length) := by
    rw [show run x (issue u.length)=_ from switched u v g b]
    refine ⟨?_,?_⟩
    · change Recurrent.toggle (run y _) _ _≠_
      simp [Recurrent.toggle]
    exact fun i h => if_neg (by omega)
  have a : x≠y := by
    intro e
    exact z.1 (by rw [e])
  have upper (d : Bool) (j : Int) (l : j>↑(Fold.window (total u v))) :
      row u v g b d j=false := by
    rw [row,install,Penta.Parity.layout]
    have h := (Fold.mount (word (groups u v g d) b) true true).right j
    simp only [Fold.mount] at h
    rw [size,amount] at h
    exact h l
  obtain ⟨k,h⟩ := exists_rightmost a (fun j e =>
    (upper false j e).trans (upper true j e).symm)
  have d := (h.after (issue u.length)).unique z
  rw [place,(time _).1] at d
  rw [show site (total u v) u.length-274+↑t=k+↑t by omega]
  exact h.after t

theorem same_west (u v : List Group) (g : Group) (b : Bool) (t : Nat)
    (j : Int) (l : j≤ -↑t) : run (row u v g b false) t j=run (row u v g b true) t j := by
  apply light_cone
  intro i _ k
  have w (d : Bool) := (Fold.mount (word (groups u v g d) b) true true).left (-i).toNat
  rw [row,row,install,install,Penta.Parity.layout,Penta.Parity.layout]
  have f := (w false).trans (w true).symm
  simp only [Fold.mount] at f
  rw [show 0-↑(-i).toNat=i by omega] at f
  exact f

end Rule30.TrackAcre
