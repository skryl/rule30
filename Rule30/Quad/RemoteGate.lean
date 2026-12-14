import Rule30.Quad.RemotePair

/-!
Both stored bits influence the same later stationary gate. Through
ten complete rounds before this gate, all four runs emit zero.
The second table varies just the two distant records at tick 544.
-/
namespace Rule30.Quad.Remote.Pair
open Compact (processor alarm)
open Station (Ready)
open Center.Reverse (word)

def eqv (p q : Bool) := p == q
def code (v : Bool) : Nat := v.toNat <<< 10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem results (p q : Bool) :
    trace (snapshot p q) 11=code (eqv p q) ∧ trace (replaced p q) 11=code (eqv p q) :=
  by decide +revert +kernel

structure Readout (x : Row) (v : Bool) : Prop where
  quiet : ∀ i<10, run x (tick i) 1=false
  restored : ∀ i<10, Ready (run x ((i+1)*272)) processor true
  carrier : word (run x 2720) 1 13=4521
  read : run x 2755 1=v
  flight : ∀ i<21, run x (2784+10*i) (-20+↑i)=(!v)
  next : Ready (run x 2992) processor (!v)
  detector : ∀ t<2992, alarm.fires (run x t) ↔ t=2755 ∧ v=true

variable {x : Row} {a : Nat} {v : Bool}

set_option exponentiation.threshold 5000 in
private theorem one (r : Ready x processor true) : word x 1 13=4521 := by
  have h := r.data
  rw [ReturnMemory.Out,Center.Cycle.Member,Int.zero_add,ReturnMemory.outgoing,if_pos rfl,
    Nat.testBit_two_pow,decide_eq_true_eq] at h
  omega

theorem readout (s : State x a) (h : trace a 11=code v) : Readout x v := by
  have e (i : Nat) (hi : i<11) : bit a i=if i=10 then v else false := by
    rw [←trace_bit a 11 _ hi,h]
    exact (show ∀ u : Bool, ∀ k : Fin 11,
      (code u).testBit k.val=if k.val=10 then u else false by decide +kernel) v ⟨i,hi⟩
  have early (i : Nat) (hi : i<10) : bit a i=false :=
    (e i (by omega)).trans (if_neg (by omega))
  have lock (i : Nat) (hi : i<10) : Ready (run x ((i+1)*272)) processor true := by
    have q := (s.at_gate i).1
    rw [early i hi] at q
    exact q
  have last : bit a 10=v := (e 10 (by decide)).trans (if_pos rfl)
  obtain ⟨r,k⟩ := s.at_gate 10
  rw [last] at r k
  refine ⟨fun i hi => (s.read i).trans (early i hi),lock,one (lock 9 (by decide)),
    (s.read 10).trans last,?_,r,?_⟩
  · intro i hi
    rw [show 2784+10*i=10*272+(64+10*i) by omega]
    exact k i hi
  intro t ht
  rw [s.report]
  constructor
  · rintro ⟨i,eq,f⟩
    unfold tick at eq
    rw [e i (by omega)] at f
    split at f
    · exact ⟨by omega,f⟩
    contradiction
  rintro ⟨rfl,u⟩
  exact ⟨10,rfl,last.trans u⟩

theorem remote (p q : Bool) : Readout (loaded p q) (eqv p q) :=
  readout (reloaded p q) (results p q).2

theorem natural (p q : Bool) : Readout (after p q) (eqv p q) :=
  readout (midpoint p q) (results p q).1

theorem autonomous (p q : Bool) :
    let x := start p q
    run x 35 1=p ∧ run x 307 1=q ∧
    run x 544 510=run x 35 1 ∧ run x 544 238=run x 307 1 ∧
    run x 3299 1=eqv (run x 544 510) (run x 544 238) ∧
    (∀ i<21, run x (3328+10*i) (-20+↑i)=(!eqv p q)) ∧
    Ready (run x 3536) processor (!eqv p q) := by
  obtain ⟨a,b⟩ := issued p q
  have u := stored p q
  have r := natural p q
  unfold after at u r
  refine ⟨a,b,u.1.trans a.symm,u.2.trans b.symm,?_,?_,?_⟩
  · rw [u.1,u.2,show 3299=544+2755 by rfl,run_add]
    exact r.read
  · intro i hi
    rw [show 3328+10*i=544+(2784+10*i) by omega,run_add]
    exact r.flight i hi
  rw [show 3536=544+2992 by rfl,run_add]
  exact r.next

theorem first_signal :
    alarm.fires (run (start false false) 3299) ∧
    ∀ t<3299, ¬alarm.fires (run (start false false) t) := by
  have s := started false false
  have f := (natural false false).detector
  unfold after at f
  constructor
  · rw [show 3299=544+2755 by rfl,run_add]
    exact (f 2755 (by decide)).mpr ⟨rfl,rfl⟩
  intro t ht hit
  by_cases hi : t≥544
  · rw [show t=544+(t-544) by omega,run_add] at hit
    have e := ((f _ (by omega)).mp hit).1
    omega
  obtain ⟨i,rfl,u⟩ := (s.report _).mp hit
  have z := (s.read i).trans u
  unfold tick at hi
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact Bool.noConfusion ((issued false false).1.symm.trans z)
  exact Bool.noConfusion ((issued false false).2.symm.trans z)

end Rule30.Quad.Remote.Pair
