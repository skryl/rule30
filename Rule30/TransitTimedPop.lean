import Rule30.TransitTimedBinary
import Rule30.TransitTimedHex

/-!
Begin at the source and follow a left-moving pair to the first
departure from 01. After the address is known, at most two raw
tap samples select the pop duration in either layout.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Timed
open HeadContact (probe)
open Queue (Panel)
open Pulse (Word)

def address (q : Panel) (x : Row) (j : Nat) :=
  x q.source && ((List.range (q.distance j)).all fun i =>
    decide (i=0) || !probe x q.source i) && probe x q.source (q.distance j)

theorem found (q : Panel) (x : Row) (j : Nat) :
    address q x j=true ↔ q.touch x j := by
  obtain ⟨a,b,_⟩ := q.geometry j
  rw [address,Queue.Panel.touch,q.blank]
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨z,f⟩,g⟩
    have h := (HeadContact.stops_iff z a).mp
      ⟨fun i lo hi => (f i hi).resolve_left (by omega),g⟩
    rw [HeadContact.Clear,b] at h
    exact ⟨⟨z,h.1⟩,h.2⟩
  rintro ⟨⟨z,f⟩,g⟩
  have h := (HeadContact.stops_iff z a).mpr (by rw [HeadContact.Clear,b];exact ⟨f,g⟩)
  refine ⟨⟨z,?_⟩,h.2⟩
  intro i hi
  by_cases e : i=0
  · exact .inl e
  exact .inr (h.1 i (by omega) hi)

namespace Binary
open Queue (launch skip body)
variable (q : Panel)

def pop (x : Row) (j : Nat) (b : Option Bool) (t : Nat) :=
  address q x j &&
    if q.after x (2^j) (q.tap (j+1)) then
      decide (t=skip j false ∧ b=if q.after x (skip j false) (q.tap (j+2))
        then none else some false)
    else decide (t=2^j ∧ b=some true)

theorem clears (j : Nat) (w : Word) :
    q.First (q.after (q.deck j w) (2^j)) (q.clear (j+1)) (2^(j+1)) := by
  rw [Queue.Panel.deck,q.clock]
  apply q.firstClear
  refine ⟨body w/2+1,?_⟩
  rw [Queue.formula,←Nat.mul_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_succ 2,
    Queue.twice,show body w+1+1=body w+2 by omega]

theorem popCheck (j : Nat) (w : Word) (k : Nat) (b : Option Bool) (t : Nat) :
    pop q (q.deck j w) k b t=true ↔ q.Pop (q.deck j w) k b t := by
  rw [pop,Bool.and_eq_true,found,Queue.Panel.Pop]
  apply and_congr_right
  intro z
  have h := q.unique z (q.touched j w)
  subst k
  have f : q.First (q.deck j w) (q.clear j) (2^j) :=
    q.firstClear (Queue.aligned ..)
  constructor
  · intro p
    refine ⟨_,f,?_⟩
    dsimp only
    split at p
    · rename_i u
      rw [if_pos u]
      obtain ⟨l,r⟩ := of_decide_eq_true p
      refine ⟨_,clears q j w,l,?_⟩
      rw [←q.plus];exact r
    rename_i u
    rw [if_neg u]
    exact of_decide_eq_true p
  rintro ⟨i,p,g⟩
  rw [q.firstUnique p f] at g
  dsimp only at g
  split
  · rename_i u
    rw [if_pos u] at g
    obtain ⟨c,v,rfl,d⟩ := g
    rw [←q.plus,q.firstUnique v (clears q j w)] at d
    rw [q.firstUnique v (clears q j w)]
    exact decide_eq_true ⟨rfl,d⟩
  rename_i u
  rw [if_neg u] at g
  exact decide_eq_true g

end Binary

namespace Hex
open HeadPilot (q live)
open Ring (scale row launch digit body skip)

def base (b : Bool) := if b then 1 else 3

def delay (x : Row) (j : Nat) :=
  let c := base (x 142)
  if q.after x (scale j*c) (q.tap (4*j+1)) then
    if q.after x (scale j*(c+2)) (q.tap (4*j+2)) then
      scale j*(c+6)
    else scale j*(c+2)
  else scale j*c

def pop (x : Row) (j t : Nat) :=
  !x 2 && address q x (4*j) && decide (t=delay x j)

def target : Option Bool → Nat
  | none => 14
  | some false => 16
  | some true => 10

theorem shape (b : Bool) (v : Option Bool) : digit b v+1+base b=target v := by
  cases v with
  | none => cases b <;> decide
  | some d => cases b <;> cases d <;> decide

theorem sample (j : Nat) (b : Bool) (w : Word) (d i : Nat)
    (h : 2^i ∣ target w.head?+d+16*body w) :
    q.after (row j (b::w)) (scale j*(base b+d)) (q.tap (4*j+i))=
      decide ((target w.head?+d+16*body w)/2^i%2=1) := by
  have e : launch j (b::w)+scale j*(base b+d)=
      2^(4*j+i)*((target w.head?+d+16*body w)/2^i) := by
    rw [launch,←Nat.mul_add,body,Nat.pow_add,Nat.mul_assoc (2^(4*j)),
      Nat.mul_div_cancel' h,←shape b]
    exact congrArg (scale j * ·) (by omega)
  rw [row,Ring.advance,e,Ring.lower _ _ (Ring.left _),q.active]

theorem elapsed (j : Nat) (b : Bool) (w : Word) :
    delay (row j (b::w)) j=skip j b w := by
  have e : row j (b::w) 142=b := by rw [(Ring.data ..).1];cases b <;> rfl
  have u := shape b w.head?
  have g : target w.head?=10 ∨ target w.head?=14 ∨ target w.head?=16 := by
    cases w with
    | nil => decide
    | cons c w => cases c <;> simp [target]
  rw [delay,e,skip]
  have s := sample j b w 0 1 (by omega)
  rw [Nat.add_zero] at s
  rw [s]
  rcases g with m|m|m
  · rw [if_pos (by rw [decide_eq_true_eq];omega),sample j b w 2 2 (by omega),if_pos (by rw [decide_eq_true_eq];omega),
      show 15-digit b w.head?=base b+6 by omega]
  · rw [if_pos (by rw [decide_eq_true_eq];omega),sample j b w 2 2 (by omega),if_neg (by rw [decide_eq_true_eq];omega),
      show 15-digit b w.head?=base b+2 by omega]
  rw [if_neg (by rw [decide_eq_true_eq];omega),show 15-digit b w.head?=base b by omega]

theorem popCheck (j : Nat) (w : Word) (k t : Nat) :
    pop (row j w) k t=true ↔ Ring.Pop (row j w) k t := by
  rw [pop,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',found,
    decide_eq_true_eq,Ring.empty]
  cases w with
  | nil => simp [Ring.noPop]
  | cons b w =>
    rw [List.isEmpty_cons]
    constructor
    · rintro ⟨⟨_,f⟩,rfl⟩
      have := q.unique f (Ring.touch j (b::w))
      rw [show k=j by omega,elapsed]
      exact Ring.pop ..
    intro g
    obtain ⟨rfl,rfl⟩ := Ring.unique (Ring.pop ..) g
    exact ⟨⟨rfl,Ring.touch ..⟩,(elapsed ..).symm⟩

end Hex
end Rule30.Rotor.Front.Pair.Compass.Timed
