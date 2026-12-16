import Rule30.CopperDartPlate

/-! Two diagnostic assignments. The first is made at the original head tap,
the second on the other rank at collision. The ordinary values give the unedited run. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
def put (x : Row) (r : Int) (v : Bool) : Row := fun i => if i=r then v else x i

variable (c : Ray) (a b u v : Bool)

def launch (u : Bool) : Row := put (plate c a b) 0 u
def arrive (u : Bool) : Row := run (launch c a b u) (flight (distance c a))
def amend (u v : Bool) : Row :=
  let g := distance c a
  put (arrive c a b u) (port g+west g) (!v)

theorem departure : Band (launch c a b u) (0-↑(distance c a)) 0 u b := by
  have p := (range c a).1
  obtain ⟨_,f,t⟩ := band c a b
  refine ⟨by simp [launch,put],?_,?_⟩
  · rw [launch,put,if_neg (by omega),f]
  intro i l h
  rw [launch,put,if_neg (by omega),t i l h]

theorem approach :
    let g := distance c a
    Ready (arrive c a b u) (port g) g u b := by
  have p := (range c a).1
  refine ⟨?_,crossing (departure c a b u) p⟩
  intro i l
  have q := placement p
  have z := shape p
  refine Eq.trans ?_ ((ready c a b).1 i l)
  exact light_cone (fun j _ e => by rw [launch,put,if_neg (by omega)])

theorem redirected :
    let g := distance c a
    Ready (amend c a b u v) (port g) g u v := by
  have z := shape (range c a).1
  obtain ⟨s,t,r,q⟩ := approach c a b u
  refine ⟨?_,?_,?_,?_⟩
  · intro i l
    rw [amend,put,if_neg (by omega),s _ l]
  · rw [amend,put,if_neg (by omega),t]
  · rw [amend,put,if_pos rfl]
  intro i l h
  rw [amend,put,if_neg (by omega),q _ l h]

theorem ordinary : launch c a b a=plate c a b := by
  funext i
  rw [launch,put];split
  · subst i;exact (band c a b).1.symm
  rfl

theorem sameContact : amend c a b u b=arrive c a b u := by
  funext i
  rw [amend,put];split
  · subst i;exact (approach c a b u).2.2.1.symm
  rfl

theorem lowerPin (t : Nat) (l : t≤flight (distance c a)) :
    run (launch c a b u) t (0-↑(distance c a)+↑t)=(!b) := by
  have p := (range c a).1
  exact (passage (departure c a b u) t (by unfold flight at l;omega)).2.1

theorem upperPin (t : Nat) (l : t≤flight (distance c a)) :
    run (launch c a b u) t (0-↑t)=u := by
  have p := (range c a).1
  exact (passage (departure c a b u) t (by unfold flight at l;omega)).1

end Rule30.Copper.Dart
