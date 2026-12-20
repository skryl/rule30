import Rule30.BobbinRelayRailTwentyThreeParallelFieldEcho

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The same two-sample decoder works in the middle of every
finite program. Each comparison pin and digit sum also has
a literal site on that finite run, even if the later script
contains a forbidden subtraction.
-/

namespace Field.Machine
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Finite

theorem append (a b : Script) (s : Tape) : emit (a++b) s=emit a (emit b s) := by
  induction a with
  | nil => rfl
  | cons o a ih => simp only [List.cons_append,emit,ih]

theorem stage (a b : Script) (c : Bool) (l : valid a ⟨c,0⟩) :
    let r := evaluate a ⟨c,0⟩
    let x := steps (seed (a++b) c) (cost a)
    Running x (16+widthOf a) r.pulses r.data ∧
      drop x (16+widthOf a)=emit b (pad (extra (a++b))) := by
  have t : Window (seed (a++b) c) 0 (14+2) (Field.head c).testBit := by
    intro i hi
    rw [Nat.zero_add]
    exact if_pos hi
  have h : Running (seed (a++b) c) 16 0 c := by
    refine ⟨rfl,⟨Live.fits_ok t ?_⟩⟩
    cases c <;> decide +kernel
  have d : drop (seed (a++b) c) 16=emit (a++b) (pad (extra (a++b))) := Rec.tail _ _ _
  rw [append] at d
  exact execute a ⟨c,0⟩ (by decide) h d l

theorem readPair {x : Tape} {n i : Nat} {c : Bool} (h : Running x (n+1) i c)
    (r : Nat) (l : r≤i) :
    let y := steps x (12*r)
    ((steps y 6 n && steps y 9 n)=true ↔ r<i) ∧
    (r=i → steps y 6 n=c) := by
  dsimp only
  by_cases e : r=i
  · subst r
    cases c
    · have a := extract h.mark 6 (q:=cold) rfl
      simp [a,Carry.bit]
    · have a := extract h.mark 6 (q:=hot) rfl
      have b := extract h.mark 9 (q:=cold) rfl
      simp [a,b,Carry.bit]
  have s : r<i := by omega
  obtain ⟨j,m⟩ := Nat.exists_eq_add_of_le (show r+1≤i by omega)
  have p := h.pulses
  rw [m] at p
  have f : Mark (steps x (12*r)) (n+1) history.reverse :=
    ⟨p.split.1.split.2.future⟩
  have a := extract f 6 (q:=hot) rfl
  have b := extract f 9 (q:=hot) rfl
  simp [a,b,s,e,Carry.bit]

theorem scan (a b : Script) (c : Bool) (l : valid a ⟨c,0⟩) (r : Nat)
    (u : r≤(evaluate a ⟨c,0⟩).pulses) :
    let y := evaluate a ⟨c,0⟩
    let g := fun d => sample (row (seed (a++b) c)) (cost a+(12*r+d)) (15+widthOf a)
    ((g 6 && g 9)=true ↔ r<y.pulses) ∧ (r=y.pulses → g 6=y.data) := by
  have h := (stage a b c l).1
  rw [show 16+widthOf a=15+widthOf a+1 by omega] at h
  dsimp only
  simp only [ordinary,steps_add]
  exact readPair h r u

theorem positive (a b : Script) (c p : Bool) (l : valid a ⟨c,0⟩) :
    sample (row (seed (a++(.compare p)::b) c)) (cost a+9) (16+widthOf a)=
      (!((evaluate a ⟨c,0⟩).pulses==0)) := by
  obtain ⟨h,d⟩ := stage a ((.compare p)::b) c l
  rw [ordinary,steps_add]
  exact Select.contact (pol:=p) h d

theorem low (a b : Script) (c u v : Bool) (m : Mode) (l : valid a ⟨c,0⟩) :
    sample (row (seed (a++(.digit u v m)::b) c)) (cost a+(12*(evaluate a ⟨c,0⟩).pulses+351))
      (16+widthOf a+507)=sum (evaluate a ⟨c,0⟩).data u v := by
  obtain ⟨h,d⟩ := stage a ((.digit u v m)::b) c l
  rw [emit,Op.emit,beforeStep] at d
  let x := steps (seed (a++(.digit u v m)::b) c) (cost a)
  let i := (evaluate a ⟨c,0⟩).pulses
  have t := Repeat.before x (16+widthOf a) (12*i)
  rw [show trace _ _ _=_ from h.pulses,d,
    ←show stack i=Twin.train history [] i from rfl,
    shiftStock,command,pack] at t
  have f := packet
    (Works.follow (readFirst (evaluate a ⟨c,0⟩).data u)
      (readSecond (evaluate a ⟨c,0⟩).data u v))
    (by omega) h.mark t
  rw [count,(spans u v).1,(spans u v).2.1] at f
  rw [ordinary,steps_add,steps_add,show 351=348+3 by decide,steps_add]
  exact measure (n:=16+widthOf a+507) f.2

end Finite
end Field.Machine

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
