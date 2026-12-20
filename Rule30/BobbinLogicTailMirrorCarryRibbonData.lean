import Rule30.BobbinLogicTailMirrorCarryRibbon

/-! An uninterrupted literal binary word can pass through the branch
decoder unmodified. A different phase pair lets one branch perform
the Fibonacci substitution on every letter of that same stored word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon
open Drift (Sends)
open Select (view)
open Ports (base phaseAt wire cross)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def path (b : Bool) := Gate.clock .zero++clock b
def border (b : Bool) (q : Digit) :=
  [4,1,4,4,Gate.cursor .zero b]++going b q
def dock (b : Bool) := base++[phaseAt b 0]++slot b 0

def init := wire (Gate.stem .zero) base 4 0 front
def done (f : Bool → Digit) := wire base [4,1,4,4] 0 4 (tuning f)
def data (f : Bool → Tape) := wire base base 0 0 (body f)

theorem bank (r : Bank) : Sends (path r.low) (r.data++init) (dock r.low) (ones r.units) := by
  have h : Sends (clock r.low) [1] (clock r.low) [1] := by
    cases r.low <;> exact ⟨rfl,rfl⟩
  have k : Sends (clock r.low) (Gate.last .zero r.low) (entry r.low) [] := by
    cases r.low <;> exact ⟨rfl,rfl⟩
  have a := (keep (Gate.retain .zero) r.units).join (Gate.drive .zero r.low)
  have u := a.thenRun ((keep h r.units).join k)
  rw [List.append_nil] at u
  have y := cross (x:=Gate.stem .zero) (y:=base) 4 0 r.low rfl (beginAt r.low)
  rw [show phaseAt r.low 4=Gate.cursor .zero r.low by cases r.low <;> rfl] at y
  simpa only [List.append_nil] using u.join y

theorem terminal (b : Bool) (f : Bool → Digit) :
    Sends (dock b) (done f) (border b (f b)) [] := by
  have y := cross (x:=base) (y:=[4,1,4,4]) 0 4 b rfl (tuned b f)
  rw [show phaseAt b 4=Gate.cursor .zero b by cases b <;> rfl] at y
  exact y

theorem putData (b : Bool) (f : Bool → Tape) : Sends (dock b) (data f) (dock b) (f b) :=
  cross 0 0 b rfl (emit b f)

def bit (a : Bool) : Digit := if a then 2 else 0
def tape (w : Word) := w.map bit
def bloom (a : Bool) : Word := if a then [false] else [false,true]
def fib (w : Word) := w.flatMap bloom
def head (b : Bool) : Tape := if b then [0,4,4,3,0] else [0,1,0,4,0]
def lane (b : Bool) := base++[phaseAt b 0]++head b

def there : Tape := [2,2,1,1,4,1,1,1,2,4,0,0,2,3,0,0,0,0,1,1,1,3,2,3,0,0,0,0,3,2,2,2,3,2,1,2,2,2,1,2,2,2]
def back : Tape := [2,3,0,2,2,2,0,0,0,1,2,1,3,2,2,1,2,2,2,2,0,0,0,2,2,2,2,3,4,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]

theorem toLane (b : Bool) : Sends (slot b 0) (view b there) (head b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem fromLane (b : Bool) : Sends (head b) (view b back) (slot b 0) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem hold (b : Bool) (w : Word) : Sends (dock b) (tape w) (dock b) (tape w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons a w ih =>
    have e : Sends (dock b) [bit a] (dock b) [bit a] := by
      apply Reel.sound
      cases a <;> cases b <;> decide +kernel
    exact e.join ih

theorem grow (b : Bool) (w : Word) :
    Sends (lane b) (tape w) (lane b) (tape (if b then fib w else w)) := by
  induction w with
  | nil => cases b <;> exact Sends.empty _
  | cons a w ih =>
    have e : Sends (lane b) [bit a] (lane b) (tape (if b then bloom a else [a])) := by
      apply Reel.sound
      cases a <;> cases b <;> decide +kernel
    cases b <;> simpa only [tape,fib,List.flatMap_cons,List.map_append,
      List.map_cons,List.map_nil,List.singleton_append,Bool.false_eq_true,if_true,if_false] using e.join ih

def fertilize (w : Word) := wire base base 0 0 there++tape w++wire base base 0 0 back

theorem plant (b : Bool) (w : Word) :
    Sends (dock b) (fertilize w) (dock b) (tape (if b then fib w else w)) := by
  have x := cross (x:=base) (y:=base) 0 0 b rfl (toLane b)
  have y := cross (x:=base) (y:=base) 0 0 b rfl (fromLane b)
  simpa only [List.nil_append,List.append_nil] using (x.join (grow b w)).join y

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon
