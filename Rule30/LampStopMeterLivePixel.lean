import Rule30.LampStopMeterLiveAlt

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 15000

/-!
The shifted auxiliary orbit agrees with the actual trajectory everywhere
except one bit. In the actual trajectory that bit is the conjunction of
the live carry and the operand. This identifies a causal intervention,
not a modification needed in the successful run.
-/
namespace Field.Machine.Finite.Beacon.Charge
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x s : Tape} {n w : Nat} {c b : Bool}

private def changes (b c : Bool) (t : Trace) :=
  (Repeat.manyBits t raw).testBit 5=(c && b) ∧
  Repeat.manyBits t (other c)=Repeat.manyBits t raw ^^^ 32

private theorem short (p q r : Carry) : changes true false
    (p::q::r::(live true false).reverse) := by
  cases p <;> cases q <;> cases r <;> unfold changes <;> decide +kernel

private theorem checked (h : Mark x n (live b c)) :
    changes b c (trace (steps x 7) n 7) := by
  by_cases l : 7≤(live b c).length
  · have e := (truncate (v:=(live b c).take 7) h
      ⟨(live b c).drop 7,(List.take_append_drop _ _).symm⟩).future
    rw [Future,List.length_take,Nat.min_eq_left l] at e
    rw [e]
    cases b <;> cases c <;> first | (exfalso; revert l; decide) | (unfold changes; decide +kernel)
  have e : b=true ∧ c=false := by cases b <;> cases c <;> revert l <;> decide
  obtain ⟨rfl,rfl⟩ := e
  rw [show 7=4+3 by rfl,steps_add,Nat.add_comm 4,Profile.join,reverse_cancel,
    show trace (steps x 4) n 4=_ from h.future]
  rw [trace,trace,trace,trace]
  exact short _ _ _

private theorem shifted (hn : 2≤n) :
    trace (steps x 7) n 7=trace (steps (shadow x n c) 7) n 7 := by
  let u := trace (steps x 7) n 7
  have l : u.length=7 := rfl
  have a : Future x n u.reverse := by rw [Future,List.length_reverse,l,List.reverse_reverse]
  have b := Race.Guard.agree hn a (east x n c)
  rw [Future,List.length_reverse,l,List.reverse_reverse] at b
  exact b.symm

private theorem progress (h : Window x n 124 w.testBit) (j : Nat) (l : j<124) :
    steps x 7 (n+j)=(Repeat.manyBits (trace (steps x 7) n 7) w).testBit j := by
  change drop (steps x 7) n j=_
  rw [Repeat.before,←Repeat.many_ok]
  exact fillLocalMany (x:=drop x n) (y:=w.testBit) h _ j l

private def head := ((stack 1).reverse.take 7).reverse

private theorem distant (hn : 2≤n) (g : Window x n 124 w.testBit)
    (e : free 122 (Range.pack w 122) head.reverse=true) :
    drop (steps x 7) (n+124)=fillTrace head (drop x (n+124)) := by
  have a : trace (steps x 7) (n+124) 7=head := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 j] at g ⊢
    exact free_ok (Range.inside g) e
  rw [Repeat.before,a]

theorem pixel (hn : 2≤n) (h : Mark x n (live b c)) (d : drop x n=prefixTape body s) :
    steps x 7 (n+5)=(c && b) ∧
    steps (shadow x n c) 7=RingScan.replace (steps x 7) (n+5) (!(c && b)) := by
  have e := bodyBits d
  obtain ⟨u,v⟩ := alternate x n c
  obtain ⟨a,r⟩ := checked h
  refine ⟨(progress e _ (by decide : 5<124)).trans a,?_⟩
  funext j
  rw [RingScan.replace]
  by_cases l : j<n
  · rw [if_neg (by omega)]
    have p (t : Nat) : ∀i<n, steps x t i=steps (shadow x n c) t i := by
      induction t with
      | zero => exact east _ _ _
      | succ t ih => exact Rec.pushSame ih
    exact (p _ _ l).symm
  by_cases w : n+124≤j
  · rw [if_neg (by omega)]
    have f := distant hn e (by decide +kernel)
    have g := distant hn u (by cases c <;> decide +kernel)
    rw [v,←f] at g
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le w
    exact congrFun g t
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
  rw [progress u _ (by omega),←shifted hn,r,Nat.testBit_xor,
    progress e _ (by omega),show (32:Nat).testBit i=decide (i=5) by
      rw [show 32=2^5 by rfl,Nat.testBit_two_pow]
      by_cases z : i=5 <;> simp [z,Ne.symm]]
  by_cases z : i=5
  · subst i
    simp [a]
  simp [z]

end Field.Machine.Finite.Beacon.Charge
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
