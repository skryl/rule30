import Rule30.CanalBallotJunctionRead
import Rule30.CanalBallotRepairClock

/-! Eight literal slots suffice to display commands 0 through 7.
Each command uses the same width on all four inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Meter.Thirteen
open Cycle (slot solo pair)
open Compass.Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 3000

def earlyTape (g : Fin 8 → Bool) : Nat → Word
  | 0 => [!g 2,g 3,g 0]
  | 1 => [!g 4,g 0] ++ slot (g 1) (g 6)
  | 2 => [g 0] ++ slot (!g 2) (g 1) ++ slot (!g 2) (g 0) ++ slot (g 3) (g 5)
  | 3 => slot (!g 6) (g 2) ++ [g 1] ++ slot (g 5) (g 0) ++ [g 7]
  | 4 => slot (g 3) (g 0) ++ slot (g 7) (g 6) ++ [g 4]
  | 5 => [g 1] ++ slot (!g 1) (g 0) ++ slot (g 5) (g 7)
  | 6 => [g 0,g 5] ++ slot (!g 5) (g 2)
  | _ => slot (g 6) (g 0) ++ [g 1]

def window (x : Row) (b : Int) (i : Fin 8) := x (b-41+1+↑(39+i.val:Nat))
def date (k : Nat) := if k<8 then k else if k=8 then 14
  else 33+258*((k-9)/3)+Repair.delay ((k-9)%3)

def tape (x : Row) (b : Int) (k : Nat) :=
  if k<8 then earlyTape (window x b) k else if k=8 then eight x (b-41)
  else
    let s := b-41-82*↑((k-9)/3)
    if (k-9)%3=0 then Repair.zero x s
    else if (k-9)%3=1 then Repair.one x s else Repair.two x s

def read (y : Nat → Row) (b : Int) (k : Nat) := tape (y (date k)) b k

variable {x : Row} {b : Int} {p q : Bool} {k : Nat}

theorem increasing (k : Nat) : date k<date (k+1) := by
  unfold date Repair.delay
  repeat' first | omega | split

set_option maxHeartbeats 1800000 in
private theorem batch : ∀ p q : Bool,∀ i : Fin 8,
    let z := Gate.advance i.val 12 (bank p q)
    Gate.toward i.val 12 (bank p q) z=true ∧
    earlyTape (fun j => z.testBit (39+j.val)) i.val=(Cycle.current (p,q) i.val).tape := by
  decide +kernel

theorem Seed.boot (h : Seed x b p q) (e u v : Bool) (a : k<8) :
    read (path x (b-41) e u v) b k=(Cycle.current (p,q) k).tape := by
  obtain ⟨f,g⟩ := batch p q ⟨k,a⟩
  have r := (h.begin.play f (by dsimp;omega)).2
  have w : window (run x k) b=
      fun i : Fin 8 => (Gate.advance k 12 (bank p q)).testBit (39+i.val) := by
    funext i
    exact r.read (by dsimp;omega)
  rw [read,date,if_pos a,tape,if_pos a,path,if_pos (by omega),w]
  exact g

def choice (p q r : Bool) : Two.Data := if r then (true,more p q) else (p,q)
def select (p q e u v : Bool) (k : Nat) : Two.Data :=
  if k<8 then (p,q) else if k=8 then choice p q e else if k=9 then choice p q (e ^^ u)
  else choice p q ((e ^^ u) ^^ v)

theorem form (p q r : Bool) :
    let d := choice p q r
    let f := more p q ^^ r
    (Cycle.current d 8).tape=(if f then solo else pair) ∧
    (Cycle.current d 9).tape=(if f then pair else solo) ∧
    (Cycle.current d 10).tape=[f] ∧
    (Cycle.current d 11).tape=(if f then solo else []) ∧
    Two.positive d=(!f) := by
  cases p <;> cases q <;> cases r <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem finalForm (p q e u v : Bool) :
    let d := choice p q ((e ^^ u) ^^ v)
    let f := result p q e u v
    (Cycle.current d 10).tape=[f] ∧
    (Cycle.current d 11).tape=(if f then solo else []) ∧
    Two.positive d=(!f) := by
  dsimp only [result]
  rw [Bool.xor_assoc, Bool.xor_assoc]
  simpa only [Bool.xor_assoc] using (form p q ((e ^^ u) ^^ v)).2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
