import Rule30.TwoReachRaceRelayReturn

/-!
Three physical arithmetic writes controlled by two first-halt streams.
In the XOR family, one decision edit changes every future bank output
and all subsequent positive Compass observations at fixed dates.
-/
namespace Rule30.Two.Reach.Race.Timed.Relay
open Feedback.Five
open Rotor.Front.Pair.Compass (Record checkpoint)

namespace Chain
variable {d : Chain} {x y : Row}

def Sensitive (d : Chain) :=
  d.a.a=0 ∧ wrap d.b=true ∧ d.c.a=0 ∧ ∀ v, d.r.issue (!v)=(!d.r.issue v)

def mark (d : Chain) (x : Row) (i : Nat) :=
  checkpoint (Velocity.head (d.middle x false)) i

structure Opposite (d : Chain) (x y : Row) : Prop where
  first : d.Trace x false
  second : d.Trace y false
  selected : d.request x false≠d.request y false
  low : d.low x false≠d.low y false
  center : d.center x false≠d.center y false
  high : d.high x false≠d.high y false
  out : d.out x false 0≠d.out y false 0
  growth : ∀ i, 0<i → i≤slots d.n → d.mark x i 3≠d.mark y i 3

theorem opposite (u : d.Sensitive) (a : d.Trace x false) (b : d.Trace y false)
    (h : x 0≠y 0) : d.Opposite x y := by
  obtain ⟨z,j,k,r⟩ := u
  have neq : d.request x false≠d.request y false := by
    rw [a.read,b.read,Bool.xor_false,Bool.xor_false,
      show y 0=(!x 0) by cases s : x 0 <;> cases t : y 0 <;> simp_all,r]
    cases d.r.issue (x 0) <;> decide
  obtain ⟨l,m,p,q⟩ := compare b a (Ne.symm neq)
  refine ⟨a,b,neq,l,m.mpr z,p.mpr ⟨z,j⟩,q.mpr ⟨z,j,k⟩,?_⟩
  intro i pos hi
  rw [mark,mark,(a.meter.1 _ pos hi).zero,(b.meter.1 _ pos hi).zero,a.borrow,b.borrow]
  cases v : d.request x false <;> cases w : d.request y false <;>
    simp [v,w] at neq <;> simp [Velocity.magnitude,z,Nat.ne_of_gt pos]

def later (d : Chain) (x : Row) (e : Bool) (i : Nat) :=
  run (Motion.test d.r x e) (d.period-13*d.r.turns+d.period*i)

theorem persistent (p : d.Fits) (u : d.Sensitive) (h : d.Ready x) (i : Nat) :
    d.Opposite (d.later x false i) (d.later x true i) := by
  have s (e : Bool) (i : Nat) : d.Trace (d.later x e i) false := by
    rw [later,run_add,←return_actual p]
    exact (round ((round h e).2.1.live (counts p).1 (counts p).2 i) false).1
  induction i with
  | zero =>
    apply opposite u (s false 0) (s true 0)
    have a := round h false
    have b := round h true
    have t := (response a.1 b.1).2.2.2.mpr ⟨u.1,u.2.1,u.2.2.1⟩
    rw [later,later,Nat.mul_zero,Nat.add_zero,←return_actual p,←return_actual p,a.2.2,b.2.2]
    exact Ne.symm t
  | succ i ih =>
    apply opposite u (s false _) (s true _)
    have next (e : Bool) : d.later x e (i+1) 0=d.out (d.later x e i) false 0 := by
      have h' : d.Ready (d.later x e i) := by
        rw [later,run_add,←return_actual p]
        exact (round h e).2.1.live (counts p).1 (counts p).2 i
      rw [←(round h' false).2.2,natural p]
      simp only [later,←run_add,Nat.mul_succ,Nat.add_assoc]
    rw [next,next]
    exact ih.out

end Chain

variable {d g : Shape} (x : Job d) (y : Job g) (h : Nat)

def machine (f : Decision.Table) (a : Rearm.Command) (b : Setup) (n c : Nat) :=
  Chain.tune (Decision.compile x y h f) a b n c

theorem arithmetic (f : Decision.Table) (a : Rearm.Command) (b : Setup) (n c : Nat)
    (q : Bool) (i : Nat) :
    let u := machine x y h f a b n c
    let v := run (u.seed q) (u.period*i)
    let j := f (v 0) (tied x y h)
    let k := j && decide (a.a=0)
    let l := !k && wrap b
    u.Trace v false ∧
      Recurrent.frame v (8+Decision.slots d g h) 5=tied x y h ∧
      u.request v false=j ∧ u.middle v false 0=k ∧ u.last v false 0=l ∧
      run (u.seed q) (u.period*(i+1)) 0=(!l && decide (c=0)) := by
  let u := machine x y h f a b n c
  have p : u.Fits := Chain.fits ..
  obtain ⟨r,t⟩ := Chain.forever p q i
  have e : u.r=Decision.compile x y h f := rfl
  have seen := r.seen
  rw [e] at seen
  dsimp only
  change u.Trace _ _ ∧ _ ∧ u.request _ _=_ ∧ u.middle _ _ 0=_ ∧ u.last _ _ 0=_ ∧ _
  refine ⟨r,(Decision.raw _ _ _ _ seen).2.1,?_⟩
  change _ ∧ _ ∧ _ ∧ run (u.seed q) (u.period*(i+1)) 0=_
  rw [t,r.result,r.carry,r.borrow,r.read,e,Decision.issue,Bool.xor_false]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem steer_forever (b : Setup) (n : Nat) (full : wrap b=true)
    (q : Bool) (i j : Nat) :
    let u := machine x y h Bool.xor Motion.zero b n 0
    let v := run (u.seed q) (u.period*i)
    u.Opposite (u.later v false j) (u.later v true j) := by
  let u := machine x y h Bool.xor Motion.zero b n 0
  have p : u.Fits := Chain.fits ..
  have t := Chain.counts p
  have r : u.Sensitive := by
    refine ⟨rfl,full,rfl,?_⟩
    intro v
    rw [show u.r=Decision.compile x y h Bool.xor by rfl,Decision.issue,Decision.issue]
    cases v <;> cases tied x y h <;> rfl
  exact Chain.persistent p r ((Guarded.start u.block q).live t.1 t.2 i) j

end Rule30.Two.Reach.Race.Timed.Relay
