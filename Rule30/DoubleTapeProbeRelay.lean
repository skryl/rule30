import Rule30.DoubleTapeProbeAlarm

/-! A second input 201 sites beyond the first. The same sensor
observes both on its successive turns. One stationary detector
evaluates four Boolean functions of the two independent inputs.
The remote site is outside the entire first sampling cone. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false
set_option exponentiation.threshold 1024

def card := pack (fun i => mark false (-406+i)) 404
def update (w : Nat) := evolve (card ||| (w <<< 404)) 404

def payload (p u : Bool) := word p ||| (u.toNat <<< 213)
def relay (p u : Bool) : Row := fun i => if i=211 then u else input p i
def table (p u : Bool) (i : Nat) := [p,!p && !u,!p && u,p && u][i]!

variable {x : Row} {n w i : Nat} {p u q : Bool}

theorem Drive.card (d : Drive x) : Fits x (-406) 404 Probe.card := by
  intro i hi
  rw [Probe.card,pack_bit,decide_eq_true hi,Bool.true_and,mark,if_pos (by omega)]
  exact d _ (by omega) (by omega)

theorem Drive.update (d : Drive x) (v : Fits x (-2) (404+n) w) :
    Fits (run x 404) (-2) n (Probe.update w) := by
  have g := d.card.join v (pack_lt _ _)
  intro i hi
  have a := Receiver.Wave.Dispatch.read g 404 i (by omega)
  rw [frame,show (-406:Int)+↑i+↑(404:Nat)= -2+↑i by omega] at a
  exact a

def upper (w : Nat) : Nat → Nat
  | 0 => w
  | i+1 => update (upper w i)

theorem Here.upper (h : Here x q) (v : Fits x (-2) (404*i+n) w) :
    Fits (run x (404*i)) (-2) n (Probe.upper w i) := by
  induction i generalizing n with
  | zero => rw [Nat.mul_zero,Nat.zero_add] at v;rw [Nat.mul_zero,run,Probe.upper];exact v
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_assoc] at v
    rw [Nat.mul_succ,run_add,Probe.upper]
    exact (h.advance i).drive.update (ih v)

theorem Here.local (h : Here x q) (v : Fits x (-2) (404*i+25) w) :
    run x (404*i+11) 11=(evolve (Probe.upper w i) 11).testBit 2 := by
  rw [run_add]
  exact Receiver.Wave.Dispatch.read (h.upper v) 11 2 (by decide)

theorem relay.ready (p u : Bool) : Here (relay p u) false := by
  have a := (input.ready p).1
  have same (j : Int) (lt : j<211) : relay p u j=input p j := if_neg (by omega)
  refine ⟨?_,?_,?_⟩
  · intro j hi
    rw [shift,same _ (by omega)]
    exact a.1 _ hi
  · intro j hj
    rw [same _ (by change j<12 at hj;omega)]
    exact a.2.now _ hj
  intro j hj
  have eq : frame (relay p u) 9 (-2+j)=frame (input p) 9 (-2+j) :=
    light_cone (fun _ _ _ => same _ (by change j<4 at hj;omega))
  exact eq.trans (a.2.later _ hj)

theorem relay.remote (p : Bool) (j : Int) :
    relay p false j≠relay p true j ↔ j=211 := by
  by_cases e : j=211 <;> simp [relay,e]

theorem relay.near (u : Bool) (j : Int) :
    relay false u j≠relay true u j ↔ j=10 := by
  by_cases e : j=211
  · subst j;simp [relay]
  rw [relay,relay,if_neg e,if_neg e,input.single]

theorem relay.blank (p u : Bool) (j : Int) (hi : 211<j) : relay p u j=false := by
  rw [relay,if_neg (by omega),input.blank _ _ (by omega)]

theorem relay.word (p u : Bool) (n : Nat) : Fits (relay p u) (-2) n (payload p u) := by
  intro i hi
  rw [relay,payload,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases e : i=213
  · subst i
    rw [if_pos (by decide)]
    cases p <;> cases u <;> decide +kernel
  rw [if_neg (by omega),input,if_neg (by omega),show (-2+↑i+2:Int).toNat=i by omega]
  by_cases lt : i<213
  · rw [decide_eq_false (by omega : ¬213≤i),Bool.false_and,Bool.or_false]
  have z : u.toNat.testBit (i-213)=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by cases u <;> decide : u.toNat<2^1)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [z,Bool.and_false,Bool.or_false]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem verified (p u : Bool) (i : Fin 4) :
    (evolve (upper (payload p u) i.val) 11).testBit 2=table p u i.val := by
  decide +revert +kernel

theorem relay.sample (p u : Bool) (i : Nat) (hi : i<4) :
    run (relay p u) (404*i+11) 11=table p u i :=
  ((relay.ready p u).local (relay.word p u _)).trans (verified p u ⟨i,hi⟩)

theorem relay.decision (p u : Bool) (i : Nat) (hi : i<4) :
    bitAt (relay p u) (i+1)=table p u i :=
  ((relay.ready p u).recur i).1.trans (relay.sample p u i hi)

theorem relay.exact (p u : Bool) (t : Nat) (le : t≤1616) :
    (alarm true).fires (run (relay p u) t) ↔
      ∃ i<4, t=404*(i+1) ∧ table p u i=true := by
  rw [(relay.ready p u).fires]
  constructor
  · rintro ⟨i,e,v⟩
    exact ⟨i,by omega,e,(relay.sample p u i (by omega)).symm.trans v⟩
  rintro ⟨i,hi,e,v⟩
  exact ⟨i,e,(relay.sample p u i hi).trans v⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
