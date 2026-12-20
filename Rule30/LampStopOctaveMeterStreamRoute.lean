import Rule30.LampStopOctaveMeterStream
import Rule30.LampStopOctaveMeterReceiver

/-!
Alignment and timing of streams with comparisons. The dimensions are
functions of the kinds and number of events, the bank capacity and the
initial clock. The controller and sampled integer never enter them.
-/
namespace Rule30.LampStop.Octave.Meter.Stream
open HiddenFollow.Phase
open Wander (Cmd space time value)

def ending (g : Nat) := clear++(field (g-1)++close)
def tape (B : Nat) (u : List Event) := compile (size B u) u++ending (size B u)
def port (A B : Nat) (u : List Event) : Int :=
  4476-↑A+↑(span (size B u) u)-↑(budget (size B u) u)+3060*↑u.length
def aim (A B : Nat) (u : List Event) :=
  A+500+3060*B+budget (size B u) u+3742+8880*size B u
def cutoff (A B : Nat) (u : List Event) := aim A B u+414
def alarmAt (A B : Nat) (u : List Event) (z : Int) := aim A B u-11940*z.toNat
def reach (B : Nat) (u : List Event) (z : Int) :=
  compile (size B u) u++(clear++field (size B u-z.toNat))
def base (A B X : Nat) := A+500+3060*(B-X)

theorem end_cost (g : Nat) (d : Bool) :
    space (ending g)=4983+11940*(g-1)+12354 ∧
    time d (ending g)=3742+8880*(g-1)+9294 ∧ value d (ending g)=true := by
  obtain ⟨m,_,n,y,_⟩ := Wander.algebra d clear (field (g-1)++close)
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra false (field (g-1)) close
  obtain ⟨p,q,z⟩ := count_size false (g-1)
  rw [ending,m,n,y,show value d clear=false by rfl,a,t,b,p,q,z,
    show space clear=4983 by rfl,show space close=12354 by rfl,
    show time d clear=3742 by rfl,show time false close=9294 by rfl]
  exact ⟨by omega,by omega,rfl⟩

theorem full (d : Bool) (B : Nat) (u : List Event) :
    space (tape B u)=span (size B u) u+4983+11940*(size B u-1)+12354 ∧
    (↑(time d (tape B u)):Int)+3060*change d (jobs u)=
      ↑(budget (size B u) u)+3742+8880*↑(size B u)+414 ∧
    value d (tape B u)=true := by
  let g := size B u
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (compile g u) (ending g)
  obtain ⟨p,q,r⟩ := steps g u d
  obtain ⟨s,k,z⟩ := end_cost g (state d (jobs u))
  rw [tape,a,t,b,p,r,s,k,z]
  have l : 0<g := by unfold g size;omega
  simp only [g] at *
  exact ⟨by omega,by omega,trivial⟩

theorem align (A B : Nat) (u : List Event) :
    port A B u-↑(space (tape B u))-1194= -519-↑(cutoff A B u) := by
  rw [(full true B u).1]
  unfold port cutoff aim size
  omega

theorem finish (A B X : Nat) (u : List Event) (h : X≤B) (d : Bool) :
    (↑(base A B X+time d (tape B u):Nat):Int)+3060*level d X u=↑(cutoff A B u) := by
  have f := (full d B u).2.1
  unfold base level cutoff aim
  omega

theorem part (B : Nat) (u : List Event) (z : Int) (l : 0<z) :
    ∃v,tape B u=reach B u z++v := by
  let g := size B u
  refine ⟨field (g-1-(g-z.toNat))++close,?_⟩
  have h : field (g-1)=field (g-z.toNat)++field (g-1-(g-z.toNat)) := by
    rw [←Gate.field_more,show g-z.toNat+(g-1-(g-z.toNat))=g-1 by omega]
  rw [tape,ending,reach,h]
  simp only [List.append_assoc,g]

theorem reach_cost (A B X : Nat) (u : List Event) (h : X≤B) (d : Bool) (e : 0<level d X u) :
    let z := level d X u
    let t := alarmAt A B u z
    let v := reach B u z
    base A B X+time d v=t ∧ port A B u-↑(space v)-675+↑t=0 ∧ value d v=false := by
  let g := size B u
  let k := g-(level d X u).toNat
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (compile g u) (clear++field k)
  obtain ⟨m,_,n,y,_⟩ := Wander.algebra (state d (jobs u)) clear (field k)
  obtain ⟨p,q,r⟩ := steps g u d
  obtain ⟨s,c,f⟩ := count_size false k
  have w := interval d B X u h
  dsimp only
  rw [reach,a,t,b,p,r,m,n,y,show value (state d (jobs u)) clear=false by rfl,
    show time (state d (jobs u)) clear=3742 by rfl,show space clear=4983 by rfl,s,c,f]
  simp only [k,g,level,alarmAt,aim,base,port,size] at *
  exact ⟨by omega,by omega,trivial⟩

end Rule30.LampStop.Octave.Meter.Stream
