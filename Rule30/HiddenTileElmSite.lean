import Rule30.HiddenTileElmBeam

/-! Place a five-cell station west of the full inverse margin.
The left context is then the same 101-cell word for every delay.
A change in the period of site zero and a horizontal bit word give
two independent ways to read the arriving marker. -/
namespace Rule30.HiddenTile.Elm
open Fir (view)
open Rotor.Front.Pair.Compass (bit stock)

def margin (t : Nat) := (7*t+80)/6
def count (t : Nat) := margin t+((17*(-8630-10*(↑t:Int))-↑(margin t))%101).toNat
def site (t : Nat) : Int := -8695+distance (count t)
def date (t : Nat) := t+travel (count t)
def look (r : Nat → Row) (t : Nat) := fun u => view (r u) (site t)
def Output (r : Nat → Row) (t : Nat) (b : Bool) := Sent (view (r t) (-8695)) b

structure Station (r : Nat → Row) (t : Nat) (b : Bool) : Prop where
  start : ∀ u<t,∀i : Fin 5,look r t u i.val=bit (10*↑u+↑i.val)
  output : Output r t b
  after : ∀u,r (t+u)=run (r t) u

def alarm (v : Nat → Row) := ∃ t,v (t+101) 0≠v t 0

variable {t u d : Nat} {x : Row} {r : Nat → Row} {a b : Bool} {j : Int}

theorem range (t : Nat) :
    -9470-7*↑t≤site t ∧ site t+4< -8790-7*↑t ∧ 12≤count t := by
  unfold site distance count margin
  omega

theorem align (t : Nat) : (90+site t-10*↑t)%101=0 := by
  unfold site distance count
  omega

theorem Output.stock (g : Output r t b) : Oak.Base (view (r t) 10) (-8799) 100 := by
  intro i l
  have e := g.1 (8705+i) (by omega)
  rw [view,show (-8695:Int)+(8705+i)=10+i by omega,wall,if_pos (by omega),Rotor.Front.Pair.Compass.stock] at e
  exact e.trans (bit.same (by omega))

theorem Output.past (g : Output (run x) t b) (l : u≤t) :
    Oak.Base (view (run x u) 10) (-8800-7*↑(t-u:Nat)) (100-10*↑(t-u:Nat)) := by
  apply Oak.background
  rw [Fir.view_run,←run_add,Nat.add_sub_of_le l]
  exact g.stock

theorem Output.clock (g : Output (run x) t b) (l : u≤t) (h : j≤4) :
    look (run x) t u j=bit (10*↑u+j) := by
  have e := g.past l (site t+j-10) (by have := range t;omega)
  rw [view,show (10:Int)+(site t+j-10)=site t+j by omega] at e
  exact e.trans (bit.same (by have := align t;omega))

theorem Output.station (g : Output (run x) t b) : Station (run x) t b :=
  ⟨fun _ l i => g.clock (by omega) (by omega),g,fun _ => run_add ..⟩

theorem Output.modified (g : Output (run x) t b) (e : Output (Alder.change x d j) t a)
    (l : d≤t) (h : -8696≤j) : Station (Alder.change x d j) t a := by
  refine ⟨?_,e,fun _ => Pine.afterEdit _ _ _ l _ _⟩
  intro u low i
  rw [←g.clock (u:=u) (by omega) (by omega)]
  rw [look,look,view,view,Alder.change]
  split
  · rfl
  rw [show u=d+(u-d) by omega,run_add,show d+(u-d)-d=u-d by omega]
  apply light_cone
  intro k _ v
  rw [Mast.flip,if_neg (by have := range t;omega)]


theorem Station.cold (g : Station r t false) (u : Nat) (i : Fin 5) :
    look r t u i.val=bit (10*↑u+↑i.val) := by
  by_cases e : u<t
  · exact g.start u e i
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have q := Sent.safe g.output (i:=distance (count t)+↑i.val)
    (by have := range t;unfold distance;omega) v
  rw [Fir.view_run,←g.after,view,←Int.add_assoc] at q
  exact q.trans (bit.same (by have := align t;unfold site at *;omega))

theorem Station.present (g : Station r t true) :
    detector.fires (look r t (date t)) ∧
    look r t (date t) 0≠bit (10*↑(date t)) := by
  have z := Sent.hit g.output (count t)
  have d := Sent.broken g.output (count t)
  rw [Fir.view_run,←g.after] at z d
  rw [view] at d
  have h : view (view (r (date t)) (-8695)) (distance (count t))=look r t (date t) := by
    funext i
    rw [look,view,view,view,site,Int.add_assoc]
  rw [date] at h
  rw [h] at z
  refine ⟨z,?_⟩
  rw [look,view,Int.add_zero,date,site]
  rwa [bit.same (i:=10*↑(t+travel (count t):Nat))
    (j:=81+distance (count t)+10*↑(travel (count t)))
    (by have := align t;unfold site at *;omega)]

theorem Station.detect (g : Station r t b) :
    (∃u,detector.fires (look r t u)) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨u,e⟩
      exact False.elim (silent (g.cold u) e)
    intro h;contradiction
  exact iff_of_true ⟨_,g.present.1⟩ rfl

theorem Station.breaks (g : Station r t b) (l : 101≤t) :
    alarm (look r t) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨u,e⟩
      have v (p : Nat) : look r t p 0=bit (10*↑p) := by
        simpa only [Int.natCast_zero,Int.add_zero] using g.cold p ⟨0,by decide⟩
      exact False.elim (e ((v _).trans ((bit.same (by omega)).trans (v _).symm)))
    intro h;contradiction
  refine iff_of_true ?_ rfl
  apply Classical.byContradiction
  intro h
  have same (u : Nat) : look r t u 0=bit (10*↑u) := by
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases e : u<101
      · simpa only [Int.natCast_zero,Int.add_zero] using g.start u (by omega) ⟨0,by decide⟩
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
      have a : look r t (v+101) 0=look r t v 0 :=
        Classical.byContradiction (fun q => h ⟨v,q⟩)
      rw [Nat.add_comm,a,ih _ (by omega)]
      exact bit.same (by omega)
  exact g.present.2 (same _)

end Rule30.HiddenTile.Elm
