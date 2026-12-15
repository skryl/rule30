import Rule30.WatchHeadCanalDuplexReport

/-! At any stage, the lower operand site carries the new register
exactly nine ordinary ticks later. Changing either operand of a
matching pair at its own instant vetoes every later report. -/
namespace Rule30.Cable.Duplex
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Dual.Guard (Pass Silent)
set_option maxRecDepth 4500

variable {K t : Nat} {ps qs : Program} {p : Pair}

theorem kill (h : t+(ps++p::qs).length=K) (e : p.1=p.2) (j : Bool) (x : Row) :
    Silent (flipCell (run (launch K t (ps++p::qs) x) (ticks ps))
      (site (station (point K t) ps) j)) (t+ticks ps) := by
  have l : t+(ps++change p j::qs).length=K := by
    simpa only [List.length_append,List.length_cons] using h
  have a : valid (ps++change p j::qs)=false := by
    have g : ((change p j).1 == (change p j).2)=false := by
      rcases p with ⟨u,v⟩
      change u=v at e
      subst v
      cases j <;> cases u <;> decide
    rw [valid,List.all_append,List.all_cons,g,Bool.false_and,Bool.and_false]
  have r := transfer l x
  rw [a,Bool.and_false] at r
  have u := timeline l
  rw [ticks,List.length_append,List.length_cons] at u
  have b : ticks (ps++change p j::qs)+lag t=ticks ps+(9+ticks qs+lag t) := by
    unfold ticks;rw [List.length_append,List.length_cons];omega
  rw [launch,splice _ _ _ _ _ _ _ (capped h)]
  apply Dual.Guard.Pass.silent (T:=T K) (d:=9+ticks qs+lag t)
  · unfold Pass launch at r
    unfold Pass
    rw [←run_add,←b]
    exact r
  unfold ticks;omega

theorem vertical (h : t+(ps++p::qs).length=K) (x : Row) :
    let m := station (point K t) ps
    let y := run (launch K t (ps++p::qs) x) (ticks ps)
    read y m=p ∧ y m=(x (point K t) && valid ps) ∧
      run y 9 (m-7)=act p (y m) := by
  have r := readout ps qs p _ _ x (capped h)
  refine ⟨r.1,r.2,?_⟩
  have g : Ready (run (launch K t (ps++p::qs) x) (ticks ps)) (station (point K t) ps) p := by
    rw [launch,advance _ _ _ _ _ (capped h),board,panel]
    apply Ready.below (ready ..)
    exact fun _ l => if_pos l
  exact g.value

theorem split (a : List Bool) {i k : Nat} (h : i<k) :
    ∃us vs : Program,us.length=i ∧ valid us=true ∧
      records k a a=us++(a[i]?.getD false,a[i]?.getD false)::vs := by
  let bs := records k a a
  have l : i<bs.length := by rw [show bs=records k a a from rfl,length];exact h
  have r := List.take_append_drop i bs
  rw [List.drop_eq_getElem_cons l] at r
  have e : bs[i]=(a[i]?.getD false,a[i]?.getD false) := List.getElem_ofFn _
  rw [e] at r
  refine ⟨_,_,List.length_take_of_le (Nat.le_of_lt l),?_,r.symm⟩
  have g : valid bs=true := matched ..
  rw [←r,valid,List.all_append,Bool.and_eq_true] at g
  exact g.1

end Rule30.Cable.Duplex
