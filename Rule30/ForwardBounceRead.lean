import Rule30.ForwardBounceLevels
import Rule30.CompassQueueEchoRun

/-!
A search is one run of the physical pair up to its next signal.
Its only returned statistic besides the signal itself is the phase
modulo seven. The record law below is proved separately from the
Rule 30 evolution. The initial read and the delayed read are the
same operation.
-/
namespace Rule30.ForwardBounce
open Rotor.Front.Pair.Compass
open Queue (budget)
open Pulse (Word)
open Ruler (frame)

structure Desk where
  time : Nat
  scene : Row
  /-- Additional ordinary ticks after the strobe, zero for Bounce. -/
  lag : Nat

def coast (d : Nat) (a : Desk) (u : Nat) : Desk :=
  ⟨u,frame a.scene (budget d (u-a.time)),a.lag⟩

abbrev Search := Desk → Desk → Nat → Prop

structure Follows (O d : Nat) (H : Search) (Ready : Desk → Prop) : Prop where
  unique : ∀ {a b c i j}, H a b i → H a c j → b=c ∧ i=j
  obtainNext : ∀ {a j}, Ready a → AtLevel (O+a.time) j →
    ∃ b, H a b (2^j%7) ∧ Ready b ∧ O+b.time=O+a.time+2^j
  move : ∀ {a j u k}, Ready a → AtLevel (O+a.time) j → a.time≤u →
    AtLevel (O+u) k → j≤k → Ready (coast d a u)

inductive Read (H : Search) : Desk → Option Bool → Desk → Prop
  | one {a b} : H a b 1 → Read H a (some true) b
  | zero {a b c} : H a b 2 → H b c 1 → Read H a (some false) c
  | empty {a b c} : H a b 2 → H b c 4 → Read H a none c

variable {O d n : Nat} {H : Search} {Ready : Desk → Prop}
  {a b c : Desk} {v u : Option Bool} {w : Word} {late : Bool}

theorem Read.unique (f : Follows O d H Ready) (h : Read H a v b) (g : Read H a u c) :
    v=u ∧ b=c := by
  cases h with
  | one i =>
    cases g with
    | one j => exact ⟨rfl,(f.unique i j).1⟩
    | zero j _ | empty j _ => have := (f.unique i j).2;contradiction
  | zero i k =>
    cases g with
    | one j => have := (f.unique i j).2;contradiction
    | zero j m =>
      obtain rfl := (f.unique i j).1
      exact ⟨rfl,(f.unique k m).1⟩
    | empty j m =>
      obtain rfl := (f.unique i j).1
      have := (f.unique k m).2
      contradiction
  | empty i k =>
    cases g with
    | one j => have := (f.unique i j).2;contradiction
    | zero j m =>
      obtain rfl := (f.unique i j).1
      have := (f.unique k m).2
      contradiction
    | empty j m =>
      obtain rfl := (f.unique i j).1
      exact ⟨rfl,(f.unique k m).1⟩

theorem Follows.pop (f : Follows O d H Ready) (g : Ready a) {bit : Bool}
    (h : O+a.time=point late n (bit::w)) :
    ∃ b, Read H a (some bit) b ∧ Ready b ∧ O+b.time=point late (n+1) w := by
  cases bit
  · have k := zero_level late n w
    rw [←h] at k
    obtain ⟨b,r,p,q⟩ := f.obtainNext g k
    rw [residue_one] at r
    rw [h,zero_date] at q
    have z := dock_level late (n+1) w
    rw [←q] at z
    obtain ⟨c,s,i,j⟩ := f.obtainNext p z
    rw [residue] at s
    rw [q,←point_dock] at j
    exact ⟨_,.zero r s,i,j⟩
  rw [one_date] at h
  have k := dock_level late (n+1) w
  rw [←h] at k
  obtain ⟨b,r,p,q⟩ := f.obtainNext g k
  rw [residue] at r
  rw [h,←point_dock] at q
  exact ⟨_,.one r,p,q⟩

theorem Follows.endmark (f : Follows O d H Ready) (g : Ready a)
    (h : O+a.time=point late n []) :
    ∃ b, Read H a none b ∧ Ready b ∧
      O+b.time=(if late then 24 else 8)*scale n [] := by
  have k := nil_level late n
  rw [←h] at k
  obtain ⟨b,r,p,q⟩ := f.obtainNext g k
  rw [residue_one] at r
  rw [h] at q
  have z := nil_next late n
  rw [←q] at z
  obtain ⟨c,s,i,j⟩ := f.obtainNext p z
  rw [residue_two] at s
  refine ⟨_,.empty r s,i,?_⟩
  rw [j,q,nil_date,scale,show level n []=3*n by simp [level,Queue.limit],
    Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
  split <;> omega

end Rule30.ForwardBounce
