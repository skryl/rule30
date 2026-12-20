import Rule30.TrackSpoolSpindleAxleStationMemory

/-!
An independent data command between two fixed program fragments.
The controller is the raw trit 0 or 1. The operand command never
depends on the opcode or on the incoming register. Nine commands
of 216 ticks suffice for every two-input Boolean function.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Weighted (Op Q cells)
open Square (duration finish)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

abbrev Opcode := Fin 16
abbrev Entry := Opcode × Bool
def calcBit (f : Opcode) (b d : Bool) := f.val.testBit (2*b.toNat+d.toNat)
def act (w : Entry) (b : Bool) := calcBit w.1 b w.2
def eval : List Entry → Bool → Bool
  | [], b => b
  | e::u,b => eval u (act e b)

def micro : Opcode → List Op × List Op
  | 0 => ([2,0],[2,0,2,0,1,1])
  | 1 => ([1,0],[0,2,2,0,1,0])
  | 2 => ([2,2],[2,0,1,2,0,1])
  | 3 => ([1,1],[2,0,1,2,0,1])
  | 4 => ([2,0],[2,2,0,1,1,1])
  | 5 => ([1,2],[0,1,2,2,0,1])
  | 6 => ([1,0],[1,2,2,0,1,0])
  | 7 => ([1,0],[2,2,0,1,1,1])
  | 8 => ([1,0],[2,0,1,2,0,1])
  | 9 => ([1,0],[0,1,2,2,0,1])
  | 10 => ([1,2],[1,0,2,2,0,1])
  | 11 => ([2,0],[0,1,2,2,0,1])
  | 12 => ([1,1],[2,2,0,1,1,1])
  | 13 => ([2,2],[2,2,0,1,1,1])
  | 14 => ([1,0],[1,0,2,2,0,1])
  | _ => ([2,0],[1,0,2,2,0,1])

def data (d : Bool) : Op := if d then 2 else 0
def before (f : Opcode) := Weighted.pad::(micro f).1
def after (f : Opcode) := (micro f).2
def command (e : Entry) := before e.1 ++ data e.2 :: after e.1
def code (w : List Entry) := w.flatMap command
def width (n : Nat) := 2954*n
def time (n : Nat) := 1956*n
def line (j : Int) (n : Nat) := j-↑(width n)
def read (j : Int) := j-882

theorem table : ∀f : Opcode,∀d : Bool,
    cells (before f)=672 ∧ cells (after f)=1956 ∧ Weighted.width (data d)=326 ∧
    (Weighted.code (data d)).testBit 116=d ∧
    cells (command (f,d))=2954 ∧
    ∀b : Bool, duration (command (f,d)) (key b)=1956 ∧
      finish (command (f,d)) (key b)=key (calcBit f b d) := by
  decide +kernel

theorem append (u v : List Entry) (b : Bool) : eval (u++v) b=eval v (eval u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons e u ih => rw [List.cons_append,eval,eval,ih]

theorem cost (w : List Entry) : cells (code w)=width w.length := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [code,List.flatMap_cons,←code,(Square.append _ _ 0).2.2,ih,
      (table e.1 e.2).2.2.2.2.1,List.length_cons]
    unfold width;omega

theorem execute (w : List Entry) (b : Bool) :
    duration (code w) (key b)=time w.length ∧ finish (code w) (key b)=key (eval w b) := by
  induction w generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons e w ih =>
    have t := ih (act e b)
    have g : duration (command e) (key b)=1956 ∧
        finish (command e) (key b)=key (act e b) :=
      (table e.1 e.2).2.2.2.2.2 b
    rw [code,List.flatMap_cons,←code,(Square.append _ _ _).1,(Square.append _ _ _).2.1,
      g.1,g.2,t.1,t.2,eval,List.length_cons]
    unfold time
    exact ⟨by omega,rfl⟩

theorem all (F : Bool → Bool → Bool) : ∃f : Opcode,∀b d,calcBit f b d=F b d := by
  let v (a b c d : Bool) := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat
  have l : ∀a b c d,v a b c d<16 := by decide
  have f (a b c d : Bool) :
      let k : Opcode := ⟨v a b c d,l _ _ _ _⟩
      calcBit k false false=a ∧ calcBit k false true=b ∧
      calcBit k true false=c ∧ calcBit k true true=d := by decide +revert
  have g := f (F false false) (F false true) (F true false) (F true true)
  refine ⟨⟨_,l (F false false) (F false true) (F true false) (F true true)⟩,?_⟩
  intro b d
  cases b <;> cases d
  · exact g.1
  · exact g.2.1
  · exact g.2.2.1
  exact g.2.2.2

end Rule30.TrackSpool.Spindle.Axle.Bank
