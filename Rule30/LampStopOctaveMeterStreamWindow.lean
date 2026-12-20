import Rule30.LampStopOctaveMeterStreamAlarm

/-!
The station for a comparison depends on the installed dimensions
and its position in the stream. Both signs arrive at that same
absolute site. Their first 17-cell reports have opposite polarities.
-/
namespace Rule30.LampStop.Octave.Meter.Stream
open HiddenFollow.Phase
open Wander (Cmd space time value)
open Gate (front finalPart sign)

def before (g X : Nat) (d : Bool) (u : List Event) :=
  compile g u++front g (level d X u)
def after (g X : Nat) (d : Bool) (u v : List Event) :=
  finalPart g (level d X u)++(compile g v++ending g)
def date (A B g X : Nat) (d : Bool) (u : List Event) :=
  base A B X+time d (before g X d u)
def station (A B : Nat) (u v : List Event) : Int :=
  let w := u++.check::v
  let g := size B w
  port A B w+↑A-175+3060*↑B+↑(budget g u)-↑(span g u)-↑(Gate.gap g)

variable {A B X g : Nat} {d : Bool} {u v : List Event}

theorem valid (d : Bool) (c : X≤B) (e : g=size B (u++.check::v)) :
    - (↑g:Int)≤level d X u ∧ level d X u≤↑g := by
  have a := interval d B X u c
  rw [size,List.length_append,List.length_cons] at e
  omega

theorem divide (d : Bool) (c : X≤B) (e : g=size B (u++.check::v)) :
    tape B (u++.check::v)=before g X d u++after g X d u v := by
  obtain ⟨a,b⟩ := valid d c e
  rw [tape,←e,(gate_split g u v).1,Gate.divide g _ a b,before,after]
  simp only [List.append_assoc]

theorem starts (g X : Nat) (d : Bool) (u v : List Event) :
    ∃q,after g X d u v=.bare::q := by
  obtain ⟨q,h⟩ := Gate.starts g (level d X u)
  rw [after,h,List.cons_append]
  exact ⟨_,rfl⟩

theorem locate (A : Nat) (d : Bool) (c : X≤B) (e : g=size B (u++.check::v)) :
    port A B (u++.check::v)-↑(space (before g X d u))-675+↑(date A B g X d u)=station A B u v ∧
    value d (before g X d u)=sign (level d X u) := by
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (compile g u) (front g (level d X u))
  obtain ⟨m,k,n⟩ := steps g u d
  obtain ⟨s,w⟩ := Gate.locate (state d (jobs u)) g _ (valid d c e).2
  unfold station
  dsimp only
  rw [←e,date,before,a,b,t,m,n,w,base]
  unfold level at s ⊢
  exact ⟨by omega,rfl⟩

theorem placement (h : A≤4400+10489*(u++.check::v).length) (B : Nat) :
    535<station A B u v ∧ station A B u v+16<port A B (u++.check::v) := by
  let g := size B (u++.check::v)
  have f := inside g u
  have w := inside g v
  obtain ⟨_,s,t⟩ := gate_split g u v
  dsimp only [station,port]
  rw [s,t]
  simp only [g,Gate.width,Gate.ticks,Gate.gap,Gate.length,size,List.length_append,
    List.length_cons] at *
  omega

theorem soon (A : Nat) (d : Bool) (c : X≤B) (e : g=size B (u++.check::v)) :
    date A B g X d u≤cutoff A B (u++.check::v) := by
  obtain ⟨_,_,_,t,_⟩ := Wander.algebra d (compile g u) (front g (level d X u))
  obtain ⟨_,k,n⟩ := steps g u d
  obtain ⟨p,q⟩ := valid d c e
  have a := (Gate.costs (state d (jobs u)) g).2.1
  rw [Gate.divide g _ p q,(Wander.algebra _ _ _).2.2.2.1] at a
  rw [date,before,t,n,base,cutoff,aim,←e,(gate_split g u v).2.2]
  have s := bound d (jobs u)
  rw [length_jobs] at s
  simp only [level,size,List.length_append,List.length_cons] at *
  omega

end Rule30.LampStop.Octave.Meter.Stream
