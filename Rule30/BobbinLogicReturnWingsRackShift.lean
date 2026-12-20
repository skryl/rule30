import Rule30.BobbinLogicReturnWingsRackArray
import Rule30.BobbinLogicReturnCompare

/-! One more sweep promotes the first survivor to the active head.
The remaining registers return to their previous format. Every
surviving count increases by a positive multiple of five, retaining
its low digit. Successor code and the new tail are branch dependent. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

abbrev Data := List Nat
abbrev Code := Nat → Tape

def next (f : Code) : Code := fun i => f (i+1)
def segment (front : Bool) (x : Nat) := if front then left x else right x
def chain (front : Bool) (f : Code) : Data → Tape
  | [] => []
  | x::xs => segment front x ++ (f 0 ++ chain false (next f) xs)

def deck (f : Code) (v : Data) : State := ⟨1,chain true f v⟩

def cursor (front : Bool) : Digit := if front then 0 else 1
def guard (front : Bool) := if front then A else C
def side (front : Bool) := if front then B else D
def marker (front : Bool) : Digit := if front then 1 else 2
def fill (b : Bool) := if b then 2 else 0
def advance (b : Bool) (n : Nat) := n + if b then 10 else 5

theorem correction (b : Bool) (n : Nat) :
    fill b+update 0 n b=advance b n := by
  cases b <;> simp [fill,update,count,gain,advance] <;> omega

def openAt (front b : Bool) :=
  Compare.place (guard front) (cursor front) ++ Reel.ticks 2 (fill b)

def closeAt (front : Bool) (w : Tape) :=
  Compare.place w (cursor front) ++ if front then [3] else []

theorem openStore (front b : Bool) (n : Nat) :
    Sends [cursor front] (openAt front b ++ Reel.ticks 2 (update 0 n b)) [cursor front]
      (guard front ++ Reel.ticks (marker front) (advance b n)) := by
  have h := Sends.row (Compare.generate (guard front) (cursor front))
  have u : Sends [cursor front] [2] [cursor front] [marker front] := by
    cases front <;> exact ⟨rfl,rfl⟩
  rw [openAt,List.append_assoc,←Reel.ticks_add,correction]
  exact h.join (Reel.copies u _)

theorem closeStore (front : Bool) (w : Tape) :
    Sends [cursor front] (closeAt front w) [1] w := by
  have h := Sends.row (Compare.generate w (cursor front))
  have u : Sends [cursor front] (if front then [3] else []) [1] [] := by
    cases front <;> exact ⟨rfl,rfl⟩
  simpa only [closeAt,List.append_nil] using h.join u

def past (front : Bool) (f : Code) := closeAt front (side front ++ f 0)

def restore (front b : Bool) (f : Code) (a : Data) : Data → Tape
  | [] => closeAt front (chain front f a)
  | n::ns => (openAt front b ++ Reel.ticks 2 (update 0 n b)) ++ past front f ++
      restore false b (next f) a ns

theorem promote (front b : Bool) (f : Code) (a ns : Data) :
    Sends [cursor front] (restore front b f a ns) [1]
      (chain front f (ns.map (advance b) ++ a)) := by
  induction ns generalizing front f with
  | nil => exact closeStore front _
  | cons n ns ih =>
    have u := ((openStore front b n).join (closeStore front (side front ++ f 0))).join
      (ih false (next f))
    have h : segment front (advance b n)=
        guard front ++ Reel.ticks (marker front) (advance b n) ++ side front := by
      cases front <;> rfl
    simp only [restore,past,List.map_cons,List.cons_append,chain,h,List.append_assoc]
    simpa only [List.append_assoc] using u

def plan (front : Bool) (p : Bool → Tape) (f : Bool → Code) (a : Bool → Data) : Data → Bank
  | [] => .endAt fun b => ⟨0,p b ++ closeAt front (chain front (f b) (a b))⟩
  | n::ns => .cell (fun b => p b ++ openAt front b) n
      (plan false (fun b => past front (f b)) (fun b => next (f b)) a ns)

theorem arranged (front b : Bool) (p : Bool → Tape) (f : Bool → Code) (a : Bool → Data)
    (ns : Data) : goal 0 b (plan front p f a ns)=
      ⟨0,p b ++ restore front b (f b) (a b) ns⟩ := by
  induction ns generalizing front p f with
  | nil => rfl
  | cons n ns ih =>
    rw [plan,goal,ih]
    simp only [pre,restore,List.append_assoc]

theorem move {x : Nat} {b : Bool} (h : Hits 0 x b) (f : Bool → Code) (a : Bool → Data)
    (ns : Data) : turns (board 0 x (plan true (fun _ => []) f a ns)) 32=
      deck (f b) (ns.map (advance b) ++ a b) := by
  have g := run h (plan true (fun _ => []) f a ns)
  rw [arranged,List.nil_append,show stages 0=31 from rfl] at g
  have u := promote true b (f b) (a b) ns
  have v := Scale.closes (a:=restore true b (f b) (a b) ns)
    (i:=[cursor true]) (p:=0) (q:=1) (by rw [u.1];rfl)
  rw [u.2] at v
  rw [show 32=31+1 from rfl,turns.add,g]
  exact v

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
