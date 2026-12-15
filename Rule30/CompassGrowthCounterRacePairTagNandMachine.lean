import Rule30.CompassGrowthCounterRacePairTagNandAlarm

/-!
An ordinary cyclic tag system with the table (0,11,ε).
A triple of original prefix items consumes no appendant.
Two unrestricted original data bits then control the rewrite.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Stop (detector)
open Cancel (meet)

def program : CTS.Program where
  size := 3
  positive := by decide
  rules i := if i.val=0 then [false] else if i.val=1 then [true,true] else []

abbrev Config := CTS.Config program
def cfg (p : Fin 3) (w : Tape) : Config := ⟨p,w⟩

def pad : Nat → Tape → Tape
  | 0,w => w
  | n+1,w => false::false::true::pad n w

def input (n : Nat) (x y : Bool) := pad (loops n) [x,y]
def left (n : Nat) (x y : Bool) (i : Nat) := pad (loops n-i-1) [x,y]
def single (x : Bool) : Tape := if x then [false] else []
def double (y : Bool) : Tape := if y then [true,true] else []

def read (c : Config) (z : Row) :=
  if c.phase.val=0 then readA z else if c.phase.val=1 then readB z else readC z

def duration (c : Config) : Nat := if c.phase.val=2 then 9 else 1
def Quiet (z : Row) (d : Nat) := ∀t<d,¬detector.fires (run z t)

inductive At : Config → Row → Prop
  | pre0 (n x y i) (h : i<loops n) :
    At (cfg 0 (false::false::true::left n x y i)) (run (field n x y) (stamp i))
  | pre1 (n x y i) (h : i<loops n) :
    At (cfg 1 (false::true::left n x y i)) (run (field n x y) (stamp i+1))
  | pre2 (n x y i) (h : i<loops n) :
    At (cfg 2 (true::left n x y i)) (run (field n x y) (stamp i+2))
  | pair {z y} (g : Gate z y) (x : Bool) :
    At (cfg 0 [x,y]) (pointIn z x)
  | older {z y} (g : Gate z y) (x : Bool) :
    At (cfg 1 (y::single x)) (step (pointIn z x))
  | generated {z y} (g : Gate z y) (x : Bool) :
    At (cfg 2 (single x ++ double y)) (run (pointIn z x) 2)
  | one {z : Row} (g : Last z) (h : Queue.Flare.first z 6) :
    At (cfg 0 [true]) z
  | zero {z : Row} (g : readB z=false) (h : Queue.Flare.first z 5) :
    At (cfg 1 [false]) z
  | empty {p z} (e : detector.eventually z) : At (cfg p []) z

variable {n i j : Nat} {x y : Bool} {z : Row} {c : Config}

theorem reads (x y : Bool) (h : i<loops n) :
    let w := field n x y
    readA (run w (stamp i))=false ∧ readB (run w (stamp i+1))=false ∧
    readC (run w (stamp i+2))=true := by
  have a : stamp i+2+9≤tick n := by unfold tick start stamp loops at *;omega
  have b : stamp i+2<meet n := by rw [tick_eq] at a;omega
  obtain ⟨f,_,q⟩ := PairTag.reads (some y) h
  dsimp only [readA,readB,readC]
  rw [untouched (by omega) (by omega),untouched (by omega) (by omega),
    untouched (by omega) (by omega),untouched (by omega) (by omega),
    untouched (by omega) (by omega),f,q]
  have e : run (seed n (some y)) (stamp i+1) 6=run ether (stamp i+1) 6 := by
    cases y
    · rw [seed,if_neg (by decide)]
      exact ahead (by simp only [west,Cancel.right];omega)
        (by simp only [east,head];unfold meet Cancel.base at b;omega)
    rw [seed,if_pos rfl]
    exact ahead_wire (by unfold Cancel.right;omega)
      (by unfold head;unfold meet Cancel.base at b;omega)
  rw [e,earlier _ (by omega) (by decide) (by decide),periodic,periodic,
    Queue.Flare.same (j:=122) (by unfold stamp;omega),if_pos (by decide),
    Queue.Flare.same (j:=126) (by unfold stamp;omega)]
  decide

theorem opened (n : Nat) (x y : Bool) :
    At (cfg 0 [x,y]) (run (field n x y) (tick n)) := by
  rw [arrives]
  exact .pair (initial n y) x

theorem begin_at (n : Nat) (x y : Bool) :
    At (CTS.initial program (input n x y)) (run (field n x y) 9) := by
  have d : 0<loops n := by unfold loops;omega
  have f : input n x y=false::false::true::left n x y 0 := by
    rw [input,left,Nat.sub_zero]
    generalize loops n=m at *
    cases m with
    | zero => omega
    | succ m => rfl
  rw [f]
  exact .pre0 n x y 0 d

theorem handoff (h : i<loops n) (x y : Bool) :
    At (cfg 0 (left n x y i)) (run (field n x y) (stamp (i+1))) := by
  by_cases p : i+1=loops n
  · rw [p,left,show loops n-i-1=0 by omega,pad]
    exact opened ..
  have e : left n x y i=false::false::true::left n x y (i+1) := by
    rw [left,left,show loops n-i-1=loops n-(i+1)-1+1 by omega,pad]
  rw [e]
  exact .pre0 n x y (i+1) (by omega)

theorem At.head (a : At c z) (h : ¬CTS.halted c) : c.tape.head?=some (read c z) := by
  cases a with
  | pre0 n x y i l => exact congrArg some (reads x y l).1.symm
  | pre1 n x y i l => exact congrArg some (reads x y l).2.1.symm
  | pre2 n x y i l => exact congrArg some (reads x y l).2.2.symm
  | pair g x => exact congrArg some (g.visible x).1.symm
  | older g x => exact congrArg some (g.nand x).1.symm
  | @generated z y g x =>
    have q := (g.nand x).2.1
    cases x <;> cases y
    · exact False.elim (h rfl)
    all_goals exact congrArg some q.symm
  | one g _ => exact congrArg some g.read.1.symm
  | zero g _ => exact congrArg some g.symm
  | empty _ => exact False.elim (h rfl)

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
