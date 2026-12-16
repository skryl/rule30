import Rule30.MovingLinkSupply

/-! A concrete course of length two in a single orbit. The input
bit controls a later return across both newly repaired links. -/
namespace Rule30.MovingLink.Course
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {d : Int} {b : Bool}

private theorem checked : ∀ v : Bool,
    inspect (landing 175 (middle v)) 53 11 (input v)=true ∧
    inspect (landing 81 (finish v)) 53 11 (middle v)=true := by
  decide +kernel

theorem start (d : Int) (b : Bool) :
    Supply (lay d 11 (input b)) d 269 (input b) :=
  ⟨lower _ _ _,fun _ _ => (upper _ _ _ _).symm⟩

theorem pin (d : Int) (b : Bool) (i : Int) :
    lay d 11 (input b) i =
      if i=d+102 then b else lay d 11 (input false) i := by
  by_cases h : i≤d
  · rw [if_neg (by omega),lay,lay,if_pos h,if_pos h]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=d+1+↑j := ⟨(i-d-1).toNat,by omega⟩
  rw [upper,upper]
  split
  · have u : j=101 := by omega
    rw [u]
    cases b <;> decide +kernel
  cases b
  · rfl
  rw [input,input,if_pos rfl,if_neg (by decide),Nat.testBit_xor,Nat.testBit_two_pow,
    decide_eq_false (by omega),Nat.xor_zero,Bool.xor_false]

theorem first (h : Supply x d 269 (input b)) :
    Link x d ∧ Supply (run x 53) (d+41) 175 (middle b) :=
  h.cross (by decide) (h.hole 24 (by decide) (by decide)
    (by cases b <;> decide +kernel)) (checked b).1

theorem second (h : Supply x d 175 (middle b)) :
    Link x d ∧ Supply (run x 53) (d+41) 81 (finish b) :=
  h.cross (by decide) (h.hole 33 (by decide) (by decide)
    (by cases b <;> decide +kernel)) (checked b).2

theorem twice (h : Supply x d 269 (input b)) :
    Steps x d 2 ∧ Supply (run x 106) (d+82) 81 (finish b) := by
  obtain ⟨a,u⟩ := first h
  obtain ⟨v,q⟩ := second u
  rw [←run_add,show d+41+41=d+82 by omega] at q
  refine ⟨?_,q⟩
  intro j l
  have e : j=0 ∨ j=1 := by omega
  rcases e with rfl|rfl
  · simpa using a
  simpa using v

theorem stop (h : Supply x d 81 (finish false)) : Locked x d 11 :=
  ⟨h.1,0x556,by decide,h.2.replace (by decide) (by decide +kernel)⟩

theorem launch (h : Supply x d 81 (finish true)) :
    trace x d 11 65 ∧ Pulse (run x 65) d :=
  h.fires (by decide) (by decide +kernel)

theorem afterHigh (h : Supply x d 269 (input true)) :
    Pulse (run x 171) (d+82) := by
  rw [show 171=106+65 by decide,run_add]
  exact (launch (twice h).2).2

theorem afterLow (h : Supply x d 269 (input false)) :
    Locked (run x 106) (d+82) 11 := stop (twice h).2

theorem quiet (h : Supply x d 269 (input false)) : Off x d := by
  apply (twice h).1.silent
  rw [show d+41*↑(2:Nat)=d+82 by omega]
  exact (afterLow h).forever

theorem returns (h : Supply x d 269 (input true)) (n : Nat) :
    First x (d-41*↑n) (429+129*n) ∧
      Pulse (run x (429+129*n)) (d-41*↑n) := by
  obtain ⟨u,v⟩ := twice h
  rw [show d+82=d+41*↑(2:Nat) by omega] at v
  obtain ⟨a,w⟩ := launch v
  have f := u.arrival a w n
  rwa [show 53*2+65+129*(2+n)=429+129*n by omega] at f

end Rule30.MovingLink.Course
