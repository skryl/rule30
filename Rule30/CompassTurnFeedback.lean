import Rule30.CompassTurnEdit

/-!
The first gate changes its raw bit from zero to one on a crest.
On the following crest two levels higher that one is the actual
selector for the second write. Altering it at the first gate
changes the later stop to a pass and reverses the adjacent XOR.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn.Panel
open Ruler (frame)
open Gray (index)

variable (q : Panel)

theorem driven (j : Nat) :
    q.stream (q.before (top j) j 0) (q.tag j)=false ∧
    q.stream (q.after (top j) j 0) (q.tag j)=true := by
  have f : q.stream (q.before (top j) j 0) (q.tag j)=false := by
    rw [before,date,(trials ..).1,top,Nat.sub_add_cancel (Nat.two_pow_pos _)]
    exact reference (q.antiperiod j)
  have e : q.signal (top j) j 0=true :=
    (q.gate (crest j).1 0).trans (crest j).2.1
  rw [signal,f,Bool.false_xor] at e
  exact ⟨f,e⟩

theorem movement {n m : Nat} (h : n≤m) :
    frame (q.entry n) (q.opening m-q.opening n)=q.entry m := by
  have e := monotone h
  rw [opening,opening,←Nat.mul_sub]
  exact q.continuous (by omega)

theorem feedback (j : Nat) :
    let a := top j
    let b := top (j+2)
    let c := top (j+3)
    let k := j+3
    let d := q.after a j 0
    let x := q.stream d
    let v := x (q.tag j)
    let t := q.opening c-q.P*d
    let y := frame (flip x (q.tag j)) t
    Hit a b ∧ q.P*d<q.opening (step a) ∧ q.opening (step a)≤q.opening b ∧
      q.opening b<q.opening c ∧ q.opening c<q.finish c k ∧
      q.finish c k<q.opening (step b) ∧
      frame x t=q.entry c ∧ v=true ∧
      q.entry c (q.selector k)=v ∧ q.write c k=(q.raw c k ^^ v) ∧
      q.Contact (q.entry c) k v ∧ q.Contact y k (!v) ∧
      ∀ i>q.tag j, y i=q.entry c i := by
  let a := top j
  let b := top (j+2)
  let c := top (j+3)
  let d := q.after a j 0
  have p := Nat.two_pow_pos j
  have e := (q.timely (crest j).1 0).2.2
  rw [(trials ..).1] at e
  change d<clock (a+1) at e
  have g : step a≤b := by unfold a b;rw [(crest j).2.2.1,top,Nat.pow_add];omega
  have u : b<c := by unfold b c top;rw [Nat.pow_add,Nat.pow_add];omega
  have w : d<clock (step a) := by
    have v := monotone (show a+1≤step a from progress a)
    exact Nat.lt_of_lt_of_le e (by omega)
  have z : d≤clock c := by
    have := monotone (show step a≤c by omega)
    omega
  have f : frame (q.stream d) (q.opening c-q.P*d)=q.entry c := by
    rw [opening,←Nat.mul_sub];exact q.continuous z
  have t := q.diagnostic (Nat.le_of_eq (crest (j+3)).1) f
  have h := q.launch (crest (j+3)).1
  have v := q.long (crest (j+2)).1 (crest (j+2)).2.1
  dsimp only at v t ⊢
  rw [(align (j+2)).1] at v
  rw [h.1] at t
  rw [(q.driven j).2]
  exact ⟨cycle _,Nat.mul_lt_mul_of_pos_left w (q.e.positive q.i),
    by change q.opening (step a)≤q.opening b;have := q.earlier g;omega,
    by change q.opening b<q.opening c;have := q.earlier (Nat.le_of_lt u);omega,
    v.2.2.2.1,v.2.2.2.2.1,f,rfl,h.2.1,by rw [Bool.xor_true];exact h.2.2.1,t⟩

end Rule30.Rotor.Front.Pair.Compass.Turn.Panel
