import Rule30.CouplerDartSignal

/-! Through the last tick before the collision can act, every site depends
on at most one operand. At contact the entire row, including the unrestricted
east, differs at exactly one site when the second operand changes. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition

open Packet Plan.Packed

variable (s : Socket) (a b : Bool)

theorem aboveLower (v : Bool) (i : Int) (l : s.lower true<i) :
    target s a b i=target s a v i := by
  have p : 0-↑(distance s.c true)<s.base true+i := by
    unfold Dart.Socket.lower Dart.Socket.upper Dart.Socket.g at l;omega
  rw [target,target,Dart.Socket.takeoff,Dart.Socket.takeoff,Dart.put,Dart.put,
    Dart.Socket.board,Dart.Socket.board,Copper.place,Copper.place,
    Dart.same _ _ _ _ p,Dart.same _ _ _ _ p]

theorem separate (t : Nat) (h : t≤flight (s.g true)) (i : Int) :
    (∀a b u,run (seed s a b) (s.time+t) i=run (seed s u b) (s.time+t) i) ∨
    (∀a b v,run (seed s a b) (s.time+t) i=run (seed s a v) (s.time+t) i) := by
  have p := s.positive true
  unfold flight at h
  by_cases e : i+↑t<s.upper true
  · left
    intro a b u
    rw [run_add,run_add,installed,installed]
    exact light_cone (fun j _ f => sameExceptHead s a b u j (by omega))
  right
  intro a b v
  rw [run_add,run_add,installed,installed]
  exact light_cone (fun j f _ => aboveLower s a b v j (by unfold Dart.Socket.lower;omega))

def westPin := 41*↑s.links+Dart.west (s.g true)
def eastPin := 41*↑s.links+Dart.east (s.g true)

theorem onlyLower (v : Bool) (i : Int) (l : i≠westPin s) :
    run (seed s a b) (s.contact true) i=run (seed s a v) (s.contact true) i := by
  unfold westPin at l
  by_cases z : i<41*↑s.links+Dart.west (s.g true)
  · rw [(mounted s a b).1 i z,(mounted s a v).1 i z]
  rw [Dart.Socket.contact,run_add,run_add,installed,installed]
  have p := (placement (s.positive true)).2
  apply light_cone
  intro j f _
  apply aboveLower
  unfold Dart.Socket.lower Dart.Socket.upper Dart.Socket.base;omega

theorem exactLower (i : Int) :
    run (seed s a false) (s.contact true) i≠run (seed s a true) (s.contact true) i ↔
      i=westPin s := by
  constructor
  · intro e
    by_cases z : i=westPin s
    · exact z
    exact False.elim (e (onlyLower s a false true i z))
  intro e
  rw [e,westPin,(mounted s a false).2.2.1,(mounted s a true).2.2.1];decide

private def adj (a b : Bool) (u v : Nat) :=
  evolve (join 1 36 (join 1 34 (Adjacent.key a b) u) v) 9

private theorem checked :
    ∀a b : Bool, ∀u∈[0,1,2,3],∀v∈[0,1,2,3],
      (adj a b u v).testBit 19=(!(a && b)) := by decide +kernel

theorem adjacent {x : Row} {d : Int} (h : Adjacent.Gate x d a b) :
    run x 9 (d+29)=(!(a && b)) := by
  obtain ⟨u,hu,ku⟩ := Ancestry.tailPair x (d+1+↑(34:Nat))
  obtain ⟨v,hv,kv⟩ := Ancestry.tailPair x (d+1+↑(34+2:Nat))
  have q : Has (run x 9) (d+1+↑(9:Nat)) 20 (adj a b u v) :=
    ((h.2.append ku).append kv).after _ (by decide)
  have e := q 19 (by decide)
  rw [show d+1+↑(9:Nat)+↑(19:Nat)=d+29 by omega] at e
  exact e.symm.trans (checked a b u hu v hv)

def delay (g : Nat) := if g=1 then 9 else 2

theorem output {x : Row} {d : Int} {g : Nat} (h : Ready x d g a b) (p : 0<g) :
    run x (delay g) (d+29)=(!(a && b)) := by
  by_cases f : g=1
  · subst g
    exact adjacent a b (Dart.adjacent h)
  rw [delay,if_neg f]
  exact (Dart.longer h p f).compute.2

theorem wire :
    run (seed s a b) (s.contact true + delay (s.g true)) (41*↑s.links+29)=(!(a && b)) := by
  rw [run_add]
  exact output a b (mounted s a b) (s.positive true)

end Rule30.Coupler.FixedPair
