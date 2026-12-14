import Rule30.Quad.ParityWord

/-!
For every finite initial word, including an even word or zero, the
whole physical row returns once per 272 ticks. Every even word in
the infinite iteration, including those after earlier reports, gives
one and only one report. The low bit reaches each return carrier.
-/
namespace Rule30.Quad.Parity
open Compact (alarm processor Last)
open Station (Ready)

def value (a n : Nat) := iterateSource next a n
def date (n : Nat) := n*272+1

theorem cell (a : Nat) : seed a 2=a.testBit 0 := ((word a) 0).symm

theorem whole (a n : Nat) : run (seed a) (n*272)=seed (value a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm,run_add,step,ih]
    simp only [value,iterateSource]


theorem check (a n : Nat) :
    alarm.fires (run (seed a) (date n)) ↔ value a n%2=0 := by
  rw [date,run_add,whole,(prepared _).detector _ (by decide),and_iff_right rfl,cell]
  exact Tap.even _

theorem reports (a t : Nat) :
    alarm.fires (run (seed a) t) ↔ ∃ n, t=date n ∧ value a n%2=0 := by
  constructor
  · intro h
    have e := (prepared (value a (t/272))).detector (t%272) (by omega)
    rw [cell,←whole,←run_add,show t/272*272+t%272=t by omega] at e
    obtain ⟨p,q⟩ := e.mp h
    exact ⟨t/272,by unfold date;omega,(Tap.even _).mp q⟩
  rintro ⟨n,rfl,h⟩
  exact (check _ _).mpr h

theorem signal (a n : Nat) :
    run (seed a) (date n) 1=(!(value a n).testBit 0) ∧
    (∀ i<21, run (seed a) (n*272+(30+10*i)) (-20+↑i)=(value a n).testBit 0) ∧
    Ready (run (seed a) (n*272+238)) processor ((value a n).testBit 0) := by
  have q := prepared (value a n)
  refine ⟨?_,?_,?_⟩
  · rw [date,run_add,whole,q.read.2,cell]
  · intro i hi
    rw [run_add,whole,q.flight i hi,cell]
  rw [run_add,whole,←cell]
  exact q.ready

theorem grows {a m : Nat} (h : Last a m) : Last (next a) (m+272) := by
  have v : Rightmost (seed a) (fun _ => false) (2+↑m) := by
    constructor
    · rw [←word,h.1];simp
    intro i hi
    rw [show i=2+↑(i-2).toNat by omega,←word,h.2 _ (by omega)]
  have empty (k : Nat) : run (fun _ => false) k=(fun _ => false) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih];rfl
  have e := v.after 272
  rw [empty,step] at e
  constructor
  · rw [word,show (2:Int)+↑(m+272)=2+↑m+↑(272:Nat) by omega]
    simpa using e.1
  intro i hi
  rw [word]
  exact e.2 _ (by omega)

def simulation : Simulation next Tap.done alarm where
  Rel a x := x=seed a
  finish := by
    rintro a _ rfl halt
    exact ⟨1,((prepared a).detector 1 (by decide)).mpr ⟨rfl,(cell a).trans halt⟩⟩
  advance := by
    rintro a _ rfl go
    refine ⟨272,by decide,step a,?_⟩
    intro t lt hit
    exact go ((cell a).symm.trans (((prepared a).detector t lt).mp hit).2)

theorem correct (a : Nat) : Halts next Tap.done a ↔ alarm.eventually (seed a) :=
  simulation.correct rfl

end Rule30.Quad.Parity
