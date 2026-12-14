import Rule30.Quad.RemoteGate
import Rule30.Quad.RemoteChain

/-!
The same two-record gate operates at unbounded locations on the
stationary machine's orbit. One comparison changes just two sites
at an arbitrary such location. Every later copy sees those choices.
The original stationary detector at site 1 is used in RemoteGate.
-/
namespace Rule30.Quad.Remote.Pair
open Store (Same view)
open Compact (alarm)
open Fresh (assign)

def shifted (x : Row) (d : Nat) := view (run x d) d

private theorem repeat_window {x : Row} {r : Int} (b : ∀ j>r, x j=false)
    (m l : Nat) (i : Int) (hi : r-i<↑m) :
    shifted x (2^m*l) i=x i := by
  induction l with
  | zero => simp [shifted,view,run]
  | succ l ih =>
    have p := Cascade.prefix_period x r b m (2^m*l) (r-i) hi
    rw [Cascade.frame,Cascade.frame,←Nat.mul_succ,
      show r+↑(2^m*(l+1):Nat)-(r-i)=↑(2^m*(l+1):Nat)+i by omega,
      show r+↑(2^m*l:Nat)-(r-i)=↑(2^m*l:Nat)+i by omega] at p
    exact p.trans ih

theorem horizontal (p q : Bool) (m l : Nat) (hm : 3706≤m) :
    Same (shifted (after p q) (2^m*l)) (after p q) (-3100) := by
  have h := Store.blank (start p q) 61 (off p q) 544
  intro i hi
  exact repeat_window h _ _ _ (by omega)

def high (m : Nat) (p q : Bool) :=
  assign (assign (run (after false false) (2^m)) (↑(2^m:Nat)+510) p)
    (↑(2^m:Nat)+238) q

def copy (m l : Nat) (p q : Bool) :=
  view (run (high m p q) (2^m*l)) (↑(2^m*(l+1):Nat))

theorem high_sites (m : Nat) (hm : 3706≤m) (p q : Bool) :
    let d : Nat := 2^m
    run (after p q) d (↑d+510)=p ∧ run (after p q) d (↑d+238)=q := by
  have h := horizontal p q m 1 hm
  rw [Nat.mul_one] at h
  exact ⟨(h 510 (by decide)).trans (stored p q).1,(h 238 (by decide)).trans (stored p q).2⟩

theorem high_same (m : Nat) (hm : 3706≤m) :
    high m false false=run (after false false) (2^m) := by
  have h := high_sites m hm false false
  funext i
  rw [high,assign,assign]
  split
  · subst i;exact h.2.symm
  split
  · subst i;exact h.1.symm
  rfl

theorem isolated (m : Nat) (p q : Bool) (i : Int)
    (a : i≠↑(2^m:Nat)+510) (b : i≠↑(2^m:Nat)+238) :
    high m p q i=run (after false false) (2^m) i := by
  rw [high,assign,if_neg b,assign,if_neg a]

private theorem prepared (m : Nat) (hm : 3706≤m) (p q : Bool) :
    Same (view (high m p q) (2^m:Nat)) (loaded p q) (-3100) := by
  have h := horizontal false false m 1 hm
  rw [Nat.mul_one] at h
  intro i hi
  simp only [view,high,loaded,assign,Int.add_right_inj]
  split
  · rfl
  split
  · rfl
  exact h i hi

theorem broadcast (m l : Nat) (hm : 3706≤m) (p q : Bool) :
    Same (copy m l p q) (loaded p q) (-3100) := by
  have f : ∀ i>(605:Int)+↑(2^m:Nat), high m p q i=false := by
    intro i hi
    rw [isolated _ _ _ _ (by omega) (by omega)]
    exact Store.blank _ _ (Store.blank _ _ (off false false) 544) _ _ hi
  intro i hi
  have z := repeat_window f m l (↑(2^m:Nat)+i) (by omega)
  rw [copy,view,Nat.mul_succ,Int.natCast_add,Int.add_assoc]
  exact z.trans (prepared m hm p q i hi)

structure Gate (y : Row) (p q : Bool) : Prop where
  data : y 510=p ∧ y 238=q
  read : run y 2755 1=eqv p q
  flight : ∀ i<21, run y (2784+10*i) (-20+↑i)=(!eqv p q)
  detector : ∀ t<2992, alarm.fires (run y t) ↔ t=2755 ∧ eqv p q=true

private theorem gate {x y : Row} {p q : Bool} (d : x 510=p ∧ x 238=q)
    (u : Readout x (eqv p q)) (h : Same y x (-3100)) : Gate y p q := by
  refine ⟨⟨(h 510 (by decide)).trans d.1,(h 238 (by decide)).trans d.2⟩,
    ((h.after 2755) 1 (by decide)).trans u.read,?_,?_⟩
  · intro i hi
    exact ((h.after _) _ (by omega)).trans (u.flight i hi)
  intro t ht
  have z : Compact.Phase (run y t) ↔ Compact.Phase (run x t) := by
    unfold Compact.Phase
    exact forall_congr' (fun i => forall_congr' (fun _ => by rw [(h.after t) _ (by omega)]))
  rw [←u.detector t ht,Compact.fires,Compact.fires,z,(h.after t) _ (by omega)]

theorem delayed (p q : Bool) (m l : Nat) (hm : 3706≤m) :
    Gate (shifted (after p q) (2^m*l)) p q :=
  gate (stored p q) (natural p q) (horizontal p q m l hm)

theorem altered (p q : Bool) (m l : Nat) (hm : 3706≤m) :
    Gate (copy m l p q) p q :=
  gate ⟨(exact p q).1,(exact p q).2.1⟩ (remote p q) (broadcast m l hm p q)

theorem distant_read (p q : Bool) (m l : Nat) (hm : 3706≤m) :
    let d := 2^m*l
    run (start p q) (3299+d) (↑d+1)=eqv (run (start p q) (544+d) (↑d+510))
      (run (start p q) (544+d) (↑d+238)) := by
  have h := delayed p q m l hm
  have d := h.data
  have a := h.read
  rw [shifted,Store.view_run,view,after,←run_add,←run_add] at a
  simp only [shifted,view,after,←run_add] at d
  dsimp only
  rw [d.1,d.2,show 3299+2^m*l=544+(2^m*l+2755) by omega]
  exact a

theorem distant_comparison (p q : Bool) (m l : Nat) (hm : 3706≤m) :
    run (high m p q) (2^m*l+2755) (↑(2^m*(l+1):Nat)+1)=eqv p q := by
  have h := (altered p q m l hm).read
  rwa [copy,Store.view_run,view,←run_add] at h

end Rule30.Quad.Remote.Pair
