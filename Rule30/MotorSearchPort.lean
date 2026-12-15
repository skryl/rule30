import Rule30.MotorRoute

/-!
A two-bit instruction is read at offsets fixed relative to the controller.
Ordinary runs need no edit. Flipping the OR cell, as a separate experiment,
tests whether it can change restoration of the entire frame seven ticks later.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
open Packet (evolve)

abbrev Pair := Bool × Bool
def occupied (p : Pair) := p.1 || p.2
def unequal (p : Pair) := p.1 ^^ p.2

/-- Word carried behind the moving head after the optional edit. -/
def modified (x : Nat) (d : Bool) :=
  advance (middle x)%2^20 + 2^20 * evolve (change d 45 (evolve (load x) 15)) 7

/-- A local code for the two output bits, the reset and the edited reset. -/
def fields (x : Nat) :=
  ((evolve (load x) 15).testBit 45, (evolve (load x) 29).testBit 42,
    enabled x, modified x true%2^62 == frame 224)

def convention (p : Pair) :=
  (occupied p,unequal p,!occupied p,occupied p)

def Aligned (x : Nat) (p : Pair) := fields x=convention p

def experiment (j : Int) (x : Nat) (d : Bool) :=
  run (flipAt d (j+90) (run (start j x) 15)) 7

theorem natural (j : Int) (x : Nat) :
    experiment j x false=run (start j x) 22 := by
  rw [experiment,unchanged,←run_add]

private theorem edit_above (j : Int) (x : Nat) (d : Bool) :
    Above (flipAt d (j+90) (run (start j x) 15)) (j+45)
      (change d 45 (evolve (load x) 15)) := by
  have h := (prepared j (load x)).data.after 15
  intro i
  rw [flipAt,start,show j+45+↑i=j+30+↑(15:Nat)+↑i by omega,h]
  cases d
  · simp [change]
  simp only [change,↓reduceIte,Bool.true_and,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem exact_row (j : Int) (x : Nat) (d : Bool) :
    experiment j x d=seed (j+2) (modified x d) := by
  have low (i : Int) (hi : i<j+52) :
      experiment j x d i=seed (j+2) (advance (middle x)) i := by
    rw [←two,←natural,experiment,experiment,unchanged]
    apply light_cone
    intro k _ hk
    rw [flipAt,decide_eq_false (show ¬k=j+90 by omega),Bool.and_false,Bool.xor_false]
  have h := prepared (j+2) (advance (middle x))
  apply Ready.whole
  constructor
  · constructor
    · intro i hi
      rw [low i (by omega),h.head.rail _ hi]
    intro i hi
    rw [low _ (by omega)]
    exact h.head.word i hi
  intro i
  by_cases small : i<20
  · rw [low _ (by omega),h.data]
    exact mod_bits (n:=20) (by unfold modified;omega) small
  obtain ⟨r,rfl⟩ : ∃ r, i=20+r := ⟨i-20,by omega⟩
  have high : modified x d >>> 20=evolve (change d 45 (evolve (load x) 15)) 7 := by
    rw [Nat.shiftRight_eq_div_pow,modified]
    omega
  rw [experiment,show j+2+30+↑(20+r:Nat)=j+45+↑(7:Nat)+↑r by omega,
    (edit_above j x d).after 7,←Nat.testBit_shiftRight,high]

private theorem frame_iff (j : Int) (w : Nat) :
    (∃ v, seed j w=start j v) ↔ w%2^62=frame 224 := by
  constructor
  · rintro ⟨v,h⟩
    have e : w=load v := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [←(prepared j w).data i,h,start,(prepared _ _).data]
    rw [e,load]
    unfold frame fixed
    omega
  intro ok
  refine ⟨w/2^62,?_⟩
  rw [start,load,←ok,Nat.mod_add_div]

variable {x : Nat} {p : Pair}

theorem ports (h : Aligned x p) (j : Int) :
    run (start j x) 15 (j+90)=occupied p ∧
    run (start j x) 29 (j+101)=unequal p := by
  have u := congrArg Prod.fst h
  have v := congrArg (fun w => w.2.1) h
  have cell := (prepared j (load x)).data
  rw [start,show j+90=j+30+↑(15:Nat)+↑(45:Nat) by omega,
    show j+101=j+30+↑(29:Nat)+↑(42:Nat) by omega,cell.after 15,cell.after 29]
  exact ⟨u,v⟩

/-- On a natural read the controller resets exactly for 00. In a separate
one-cell intervention the outcome reverses on all four input pairs. -/
theorem control (h : Aligned x p) (j : Int) (d : Bool) :
    (∃ v, experiment j x d=start (j+2) v) ↔ occupied p=d := by
  cases d with
  | false =>
    have e : enabled x=(!occupied p) := congrArg (fun w => w.2.2.1) h
    rw [natural,cycle_iff,e,Bool.not_eq_true']
  | true =>
    have e : (modified x true%2^62 == frame 224)=occupied p :=
      congrArg (fun w => w.2.2.2) h
    rw [exact_row,frame_iff,←e,beq_iff_eq]

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
