import Rule30.CompassQueueFlarePanelTrial

/-! The optional far record is unchanged by the extra copies.
When times would be too late to exploit the gap to the marker,
the new row and the original Ribbon row coincide. -/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
open Queue.Flare
open Pulse (Word)
open Relay (geometry capAt endAt End Before)
open Ribbon (record size layout Clean)

variable {w v : Word} {t u : Nat}

private theorem marker (w : Word) : End (board w) (endAt (size w)) := by
  have := geometry (size w)
  have r : record w=capAt (size w)+8 := rfl
  refine ⟨by rw [tail _ _ (by omega)];exact (Ribbon.marker w).1,?_⟩
  intro j l
  rw [tail _ _ (by omega)]
  exact (Ribbon.marker w).2 _ l

private theorem separation (h : run (board w) t=run (board v) u) :
    endAt (size w)+↑t=endAt (size v)+↑u := by
  have a := (marker w).moves t
  rw [h] at a
  exact a.unique ((marker v).moves u)

private theorem left (j : Int) (lo : record w+↑w.length+↑t≤j) (hi : j≤endAt (size w)-↑t) :
    run (board w) t j=decide (j=endAt (size w)-↑t) := by
  rw [←Ribbon.left j lo hi]
  exact light_cone (fun i l _ => tail _ _ (by unfold record at lo;omega))

private theorem late (h : run (board w) t=run (board v) u) (e : size w<size v) :
    40+572*size w<t := by
  have q := separation h
  have := geometry (size w)
  have := geometry (size v)
  have r : record w=capAt (size w)+8 := rfl
  have s : size w=w.length+2 := rfl
  have r2 : record v=capAt (size v)+8 := rfl
  have s2 : size v=v.length+2 := rfl
  by_cases l : 40+572*size w<t
  · exact l
  let j := endAt (size w)-↑t
  have a := left (w:=w) (t:=t) j (by unfold j;omega) (by unfold j;omega)
  have b := left (w:=v) (t:=u) j (by unfold j;omega) (by unfold j;omega)
  rw [h,b,decide_eq_false (by unfold j;omega),decide_eq_true rfl] at a
  contradiction

private def Live (w : Word) (t : Nat) := ∀ j<t, ¬lit (run (board w) j)

private theorem outlasts (p : ∀ j≤40+572*size w, ¬lit (run (board w) j)) :
    Clean (layout w) := by
  rcases Ribbon.all w with ⟨_,z⟩|⟨i,_,z⟩
  · exact z
  have := z.inside
  have := Ribbon.width w
  exact False.elim (p _ (by unfold size;omega) (fired z).1)

private theorem cannot (a : Live w t) (b : Live v u)
    (h : run (board w) t=run (board v) u) (l : size w<size v) : False := by
  have e := late h l
  have p := outlasts (w:=w) (fun j k => a _ (by omega))
  have q : Clean (layout v) := by
    apply outlasts
    intro j _
    by_cases f : j<u
    · exact b _ f
    rw [show j=u+(j-u) by omega,run_add,←h,←run_add]
    exact fun m => silent p ⟨_,m⟩
  unfold Live at a b
  rw [intact p] at a h
  rw [intact q] at b h
  exact (Nat.ne_of_lt l) (Ribbon.resolved a b h).1

private theorem original (e : size w=size v) (h : board w=board v) : w=v := by
  have u : w.length=v.length := by unfold size at e;omega
  have g : record w=record v := by rw [record,record,e]
  refine List.ext_getElem u ?_
  intro k l m
  rw [←Ribbon.original w k l,←Ribbon.original v k m,←tail _ _ (by unfold record;omega),
    ←tail _ _ (by unfold record;omega),h,g]

theorem unique (a : Before w t) (b : Before v u) (h : view w t=view v u) :
    w=v ∧ t=u := by
  rw [view,view,encoded,encoded] at h
  have p : Live w (clock t) := fun j l => quiet a _ (by omega)
  have q : Live v (clock u) := fun j l => quiet b _ (by omega)
  have e : size w=size v := by
    rcases Nat.lt_trichotomy (size w) (size v) with l|l|l
    · exact False.elim (cannot p q h l)
    · exact l
    exact False.elim (cannot q p h.symm l)
  have d := separation h
  rw [e] at d
  have f : t=u := by unfold clock at d;omega
  subst u
  exact ⟨original e (Relay.back (marker w) (by rw [e];exact marker v) h),rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
