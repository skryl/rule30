import Rule30.TrackSpoolSpindleAxleDialMeterBoard

/-!
A signed timing register behind the generated controller. Each updated
Boolean value can add one, subtract one or leave the time unchanged.
Lengths and the compensating phase depend only on the number of records.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Bank (Boot Entry act)
open Ruler (frame)
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

abbrev Sign := Fin 3
abbrev Order := Entry × Sign
abbrev ListOf := List Order

def delay : Sign → Program
  | 0 => [.op 0,.op 0]
  | 1 => [.op 1,.op Weighted.plus]
  | 2 => [.op Weighted.minus,.op 0]

def weight : Sign → Int
  | 0 => 0
  | 1 => 1
  | 2 => -1

def charge (g : Sign) (b : Bool) := if b then weight g else (0:Int)
def record (e : Order) := command e.1 ++ delay e.2
def blocks (s : ListOf) := s.flatMap record
def plan (s : ListOf) := blocks s ++ exit
def value : ListOf → Bool → Bool
  | [],b => b
  | e::w,b => value w (act e.1 b)
def count : ListOf → Bool → Int
  | [],_ => 0
  | e::w,b => charge e.2 (act e.1 b) + count w (act e.1 b)

def base (T n : Nat) := beginAt T+2184*n+228
def phase (T n : Nat) := 4-(base T n/12)%4
def address (T n : Nat) := register T-↑(3296*n+346:Nat)
def prepared (x y : Row) (T : Nat) (w : ListOf) := board x y T (plan w) (phase T w.length)
def arrive (T : Nat) (w : ListOf) (b : Bool) := total T b (plan w)
def mod4 (c : Int) : Fin 4 := ⟨(c%4).toNat,by omega⟩

theorem waitScore : ∀g : Sign,cells (delay g)=652 ∧
    ∀b : Bool,finish (delay g) (key b)=key b ∧
      (time (delay g) (key b):Int)=432+12*charge g b := by
  decide +kernel

theorem cost (e : Order) (b : Bool) :
    cells (record e)=3296 ∧ finish (record e) (key b)=key (act e.1 b) ∧
      (time (record e) (key b):Int)=2184+12*charge e.2 (act e.1 b) := by
  have h := operation e.1
  have p := plus (command e.1) (delay e.2) (key b)
  have z := waitScore e.2
  rw [record,p.1,p.2.2,p.2.1,h.1,(h.2 b).2,(h.2 b).1,z.1,(z.2 _).1,
    Int.natCast_add,(z.2 _).2]
  exact ⟨rfl,rfl,by omega⟩

theorem score (w : ListOf) (b : Bool) :
    cells (blocks w)=3296*w.length ∧ finish (blocks w) (key b)=key (value w b) ∧
      (time (blocks w) (key b):Int)=2184*↑w.length+12*count w b := by
  induction w generalizing b with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e w ih =>
    have h := cost e b
    have p := plus (record e) (blocks w) (key b)
    have z := ih (act e.1 b)
    rw [blocks,List.flatMap_cons,←blocks,p.1,p.2.2,p.2.1,h.1,h.2.1,z.1,z.2.1,
      Int.natCast_add,h.2.2,z.2.2,value,count,List.length_cons]
    exact ⟨by omega,rfl,by omega⟩

theorem terminal (w : ListOf) (T : Nat) (b : Bool) :
    stop T (plan w)=address T w.length ∧
    finish (plan w) (key b)=Ruler.pulse (!(value w b)) ∧
    (arrive T w b:Int)=↑(base T w.length)+12*count w b := by
  have z := score w b
  have p := plus (blocks w) exit (key b)
  unfold stop address arrive total base plan
  rw [p.1,p.2.2,p.2.1,z.1,z.2.1,show cells exit=346 by rfl,
    show time exit (key (value w b))=228 by cases value w b <;> rfl,
    show finish exit (key (value w b))=Ruler.pulse (!(value w b)) by cases value w b <;> rfl,
    Int.natCast_add,Int.natCast_add,Int.natCast_add,z.2.2]
  exact ⟨rfl,rfl,by omega⟩

theorem residue (w : ListOf) (T : Nat) (b : Bool) :
    digit (phase T w.length+arrive T w b/12)=mod4 (count w b) := by
  have h := (terminal w T b).2.2
  apply Fin.ext
  simp only [digit,phase,mod4]
  omega

variable {x : Row} {T L : Nat} {b : Bool}

theorem read (h : Boot x T L b) (y : Row) (w : ListOf) :
    12∣arrive T w b ∧
    (arrive T w b:Int)=↑(base T w.length)+12*count w b ∧
    Branch (frame (prepared x y T w) (arrive T w b))
      (address T w.length) (mod4 (count w b)) (value w b) := by
  obtain ⟨s,g,t⟩ := terminal w T b
  have a := actual h g y (phase T w.length)
  refine ⟨a.1,t,?_⟩
  rw [←s,←residue w T b]
  exact a.2.2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
