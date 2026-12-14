import Rule30.PairCuts
import Rule30.PulseCycle

/-!
The signal has two independent choices. A 19-site displacement
changes X. The phase together with the displacement determines Y.
Both registers are single cells and the same two sites serve for
all four assignments.
-/
namespace Rule30.Rotor.Front.Pair
open Ruler

abbrev State := Bool × Bool
abbrev Program := Nat → Bool

def width (c : Bool) := if c then 243 else 1963
def duration (c : Bool) := if c then 195 else 1560
def driver (c : Bool) := if c then half else shared
def seam (c : Bool) : Int := -2457-↑(width c)

def act (c : Bool) (s : State) : State :=
  if c then (s.1,!s.2) else (!(s.1 && s.2),s.1)

def group (s : State) := if s.1==s.2 then b else a
def span (s : State) : Nat := (if s.1==s.2 then 46 else 38)+(if s.1 then 0 else 19)

def word (c : Bool) : State → Nat
  | (false,false) => if c then u00 else w00
  | (false,true) => if c then u01 else w01
  | (true,false) => if c then u10 else w10
  | (true,true) => if c then u11 else w11

def ticket (c : Bool) := word c (true,false)
def head (s : State) := word false s >>> 1963

def Face (s : State) (y : Row) := Mark (group s) (span s) (head s) y (-2457)
def Enter (c : Bool) (s : State) (y : Row) :=
  Mark (group s) (width c + span s) (word c s) y (seam c)

def Cert (c : Bool) (s : State) :=
  Route (group s) (group (act c s)) (width c + span s) (span (act c s))
    (word c s) (driver c) (duration c)

theorem width_pos (c : Bool) : 0<width c := by cases c <;> decide
theorem span_bound (s : State) : 35<span s := by
  rcases s with ⟨_|_,_|_⟩ <;> decide

private def key (s : State) := if s.1==s.2 then 73 else 78

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
private theorem table (s : State) (c : Bool) :
    (word c s >>> width c)=head s ∧
    LowEq (ticket c) (word c s) (width c) ∧
    LowEq (evolve (word c s) (duration c)) (head (act c s)) (span (act c s)) ∧
    (head s).testBit 1=s.1 ∧ (head s).testBit 35=s.2 ∧
    key s<(group s).count ∧
    ((head s >>> span s) &&& mask (group s).width)=(group s).word (key s) := by
  rcases s with ⟨_|_,_|_⟩ <;> cases c <;> decide +kernel

variable {c : Bool} {s : State} {y : Row}

theorem Face.read (h : Face s y) : y (-2456)=s.1 ∧ y (-2422)=s.2 := by
  have a := table s false
  have b := span_bound s
  exact ⟨(h.1 1 (by omega)).trans a.2.2.2.1,(h.1 35 b).trans a.2.2.2.2.1⟩

theorem Face.of_head (s : State)
    (h : ∀ i : Nat, y (-2457+i)=(head s).testBit i) : Face s y := by
  obtain ⟨_,_,_,_,_,lt,eq⟩ := table s false
  refine ⟨fun i _ => h i,_,lt,?_⟩
  intro i hi
  rw [← eq,Nat.testBit_and,Nat.testBit_shiftRight,
      show mask (group s).width=Rule30.Plan.Packed.ones _ by rfl,
      Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true,
      show (-2457:Int)+↑(span s)+i= -2457+↑(span s+i:Nat) by omega,h]

theorem enter (h : Face s y) (lower : Fits y (seam c) (width c) (ticket c)) :
    Enter c s y := by
  obtain ⟨top,strip,_⟩ := table s c
  constructor
  · intro i lt
    by_cases l : i<width c
    · exact (lower _ l).trans (strip.read _ l)
    have e := h.1 (i-width c) (by omega)
    rw [← top,Nat.testBit_shiftRight,show width c+(i-width c)=i by omega,
        show (-2457:Int)+↑(i-width c:Nat)=seam c+i by unfold seam;omega] at e
    exact e
  rw [show seam c+↑(width c+span s:Nat)= -2457+↑(span s) by unfold seam;omega]
  exact h.2

theorem Cert.step (h : Cert c s) (entry : Enter c s y) :
    Face (act c s) (shift (frame y (duration c)) (-↑(width c))) ∧
    Columns (driver c) (duration c) y (seam c) := by
  obtain ⟨out,cols⟩ := h _ _ entry
  have eq := (table s c).2.2.1
  refine ⟨⟨?_,?_⟩,cols⟩
  · intro i hi
    rw [shift,show (-2457:Int)+↑i+ -↑(width c)=seam c+i by unfold seam;omega,out.1 _ hi,eq.read _ hi]
  obtain ⟨k,lt,g⟩ := out.2
  refine ⟨k,lt,fun i hi => ?_⟩
  rw [shift,show (-2457:Int)+↑(span (act c s))+i+ -↑(width c)=
       seam c+↑(span (act c s))+i by unfold seam;omega,g _ hi]

end Rule30.Rotor.Front.Pair
