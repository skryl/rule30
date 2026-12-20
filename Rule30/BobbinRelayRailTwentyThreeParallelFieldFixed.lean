import Rule30.BobbinRelayRailTwentyThreeParallelFieldProgramScan

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An interface check for repeated pulse arithmetic. At any boundary
that has the arithmetic interface both now and twelve ticks later,
agreement of the next three supply bits forces a positive count.
No restrictions are placed on anything farther west.
-/

namespace Field.Machine.Fixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def Same (x y : Tape) := ∀ j<3,x j=y j

variable {x y s : Tape} {n i : Nat} {c : Bool}

private theorem pack (s : Tape) : ∃w : Fin 8, Same s w.val.testBit := by
  have e (a b c : Bool) : ∃ w : Fin 8,∀ j : Fin 3,
      (if j.val=0 then a else if j.val=1 then b else c)=w.val.testBit j.val := by
    refine ⟨⟨a.toNat+2*b.toNat+4*c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩,?_⟩
    decide +revert +kernel
  obtain ⟨w,h⟩ := e (s 0) (s 1) (s 2)
  refine ⟨w,?_⟩
  intro j hj
  have g := h ⟨j,hj⟩
  rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl <;> exact g

def block (c : Bool) (q : Carry) : Trace :=
  if c then (register true).reverse else q::(register false).reverse

private theorem separate (w : Fin 8) (c : Bool) (q : Carry)
    (h : legal5 (([cold,cold,hot]++block c q).take 5)=true) :
    ¬∀j : Fin 3,(Repeat.manyBits (block c q) w.val).testBit j.val=w.val.testBit j.val := by
  cases q <;> decide +revert +kernel

private theorem lead {j : Nat} {d : Bool} (h : Running x n j d) :
    trace (steps x 3) n 3=[cold,cold,hot] := by
  have a := headTrace h
  let z := firstTrace d (j==0)
  have e : z.take 3=[hot,cold,cold] := by
    unfold z
    cases d <;> cases (j==0) <;> rfl
  have f := Live.split (x:=x) (n:=n) (u:=[cold,cold,hot]) (a:=z.drop 3)
    (by rw [show [cold,cold,hot].reverse=z.take 3 from e.symm,List.take_append_drop];exact a)
  exact f.1

theorem altered {j : Nat} {d : Bool} (h : Mark x n (register c))
    (v : Running (steps x 12) n j d) (a : Same (drop x n) s) :
    ¬Same (drop (steps x 12) n) s := by
  obtain ⟨w,g⟩ := pack s
  have b : Same (drop x n) w.val.testBit :=
    fun j hj => (a j hj).trans (g j hj)
  have r : ∃q,trace (steps x 12) n 12=block c q := by
    cases c
    · refine ⟨state (steps x 12) n,?_⟩
      change _=state (steps x 12) n::(register false).reverse
      rw [trace,show scan (steps x 12)=steps x 11 from recover _]
      exact congrArg _ h.future
    exact ⟨cold,h.future⟩
  obtain ⟨q,u⟩ := r
  have z : trace (steps x 15) n 15=[cold,cold,hot]++block c q := by
    rw [show 15=12+3 by decide,steps_add,Nat.add_comm 12,Profile.join,reverse_cancel,lead v,u]
  have p := five (steps x 15) n
  rw [show 15=5+10 by decide] at z
  rw [Profile.join] at z
  have m := congrArg (List.take 5) z
  rw [List.take_left' (size _ _ _)] at m
  intro l
  apply separate w c q (by rw [←m];exact p)
  intro j
  rw [←Repeat.many_ok,←fillLocalMany b (block c q) j.val j.isLt,←u,←Repeat.before]
  exact (l j.val j.isLt).trans (g j.val j.isLt)

theorem positive {j : Nat} {d : Bool} (h : Running x n i c)
    (v : Running (steps x 12) n j d) (a : Same (drop x n) s)
    (b : Same (drop (steps x 12) n) s) : 0<i := by
  cases i with
  | zero => exact False.elim ((altered h.mark v a) b)
  | succ k => omega

theorem unique {j : Nat} {b : Bool} (hn : 2≤n)
    (h : Running x n i c) (g : Running x n j b) : i=j ∧ c=b := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n by omega)
  rw [Nat.add_comm] at h g
  have e := Finite.readPair h (min i j) (Nat.min_le_left _ _)
  have t := Finite.readPair g (min i j) (Nat.min_le_right _ _)
  have l : i=j := by
    have a := e.1.symm.trans t.1
    omega
  subst j
  exact ⟨rfl,(e.2 (Nat.min_self _)).symm.trans (t.2 (Nat.min_self _))⟩

end Field.Machine.Fixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
