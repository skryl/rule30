import Rule30.CanalBallotLatchClock
import Rule30.CanalBallotReleaseTag

/-! Four fixed cyclic tag inputs on the two-contact sender. At
successive command dates the retained column itself is a literal
in the tape, then the second input determines a new slot. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
open Meter.Thirteen.Cycle (slot)
open Compass.Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 6400
set_option maxHeartbeats 9500000

def source (a v : Bool) := Release.current (!a) true v

def early (g : Fin 55 → Bool) : Nat → Bool × Bool × Bool
  | 0 => (g 46,g 54,!g 50)
  | 1 => (!g 47,g 53,g 50)
  | 2 => (g 48,!g 53,g 50)
  | 3 => (!g 49,g 53,g 50)
  | 4 => (g 50,!g 52,!g 49)
  | 5 => (g 49,g 53,g 50)
  | 6 => (!g 51,g 53,!g 50)
  | 7 => (g 49,!g 54,!g 50)
  | 8 => (!g 50,g 52,!g 49)
  | 9 => (g 50,!g 53,g 48)
  | _ => (!g 48,!g 52,!g 50)

def original (g : Fin 55 → Bool) (k : Nat) : Word :=
  let (a,v,z) := early g k
  [a,z,z,!z,v,a,!z,z,z,!v,!a].drop k ++
    slot (decide (0<k) && a) z ++ slot (decide (3<k)) z ++
    slot (decide (4<k) && v) (!z) ++ slot (decide (5<k) && a) z ++
    slot (decide (5<k) && a) (!z) ++ slot (decide (6<k)) z ++
    slot (decide (9<k) && !v) z

def generated (g : Fin 55 → Bool) : Nat → Word
  | 11 => slot (!g 29) (g 5) ++ [g 5,g 44,!g 49,g 49] ++ slot (!g 29) (g 5)
  | 12 => slot (g 24) (g 5) ++ [!g 48,!g 40,g 40] ++ slot (g 24) (g 5)
  | 13 => slot (!g 15) (!g 30) ++ [g 30,!g 30] ++ slot (!g 27) (!g 5)
  | 14 => slot (g 31) (g 5) ++ slot (!g 5) (!g 5) ++ slot (!g 6) (g 5) ++ [!g 30]
  | 15 => slot (g 30) (!g 4) ++ [!g 31,!g 5] ++ slot (g 5) (g 5)
  | 16 => slot (!g 15) (!g 4) ++ [g 22] ++ slot (g 5) (!g 22)
  | 17 => [g 24] ++ slot (g 5) (g 20)
  | 18 => slot (!g 5) (!g 4) ++ slot (g 29) (!g 4) ++ slot (g 29) (!g 4) ++ [g 4]
  | k => original g k

def tick : Nat → Nat
  | 11 => 51 | 12 => 90 | 13 => 125 | 14 => 176
  | 15 => 180 | 16 => 193 | 17 => 206 | 18 => 219
  | 19 => 226 | 20 => 232 | k => k

def date (k : Nat) := if k<21 then tick k else
  233+13*((k-21)/3)+(if (k-21)%3=0 then 0 else if (k-21)%3=1 then 1 else 11)

def window (x : Row) (s : Int) (i : Fin 55) := x (s+1+↑i.val)
def nineteen (x : Row) (s : Int) := [!x (s+5)] ++ slot (x (s+10)) (x (s+6))
def twenty (x : Row) (s : Int) := slot (!x (s+6)) (x (s+5))
def tape (x : Row) (s : Int) (k : Nat) : Word :=
  if k<19 then generated (window x s) k else if k=19 then nineteen x s
  else if k=20 then twenty x s else Release.clockTape x s
def read (y : Nat → Row) (s : Int) (k : Nat) := tape (y (date k)) s k

variable {x : Row} {b s : Int} {a v e : Bool} {k : Nat}

theorem increasing (k : Nat) : date k<date (k+1) := by
  by_cases g : k<21
  · exact (show ∀j : Fin 21,date j.val<date (j.val+1) by decide) ⟨k,g⟩
  unfold date
  repeat' first | omega | split

private theorem batch (a v : Bool) : ∀i : Fin 19,
    let z := Gate.advance (tick i.val) 12 (bank a v)
    generated (fun j => z.testBit j.val) i.val=(source a v i.val).tape := by
  cases a <;> cases v <;> decide +kernel

theorem Seed.boot (h : Seed x b a v) (e : Bool) (l : k<19) :
    read (path x (b-41) e) (b-41) k=(source a v k).tape := by
  have t : tick k<223 := (show ∀i : Fin 19,tick i.val<223 by decide) ⟨k,l⟩
  have r := (h.begin.play (initialPart (k:=tick k) (earlierInput a v).1 (by omega)) (by omega)).2
  have g : window (run x (tick k)) (b-41) =
      fun j : Fin 55 => (Gate.advance (tick k) 12 (bank a v)).testBit j.val := by
    funext i
    exact r.read (by omega)
  rw [read,tape,if_pos l,date,if_pos (by omega),path,if_pos t,g]
  exact batch a v ⟨k,l⟩

private theorem pins : ∀a v : Bool,∀i : Fin 16,
    let z := extend a v i
    let f := Gate.advance 3 1 z
    let g := Gate.advance 9 1 z
    Gate.toward 3 1 z f=true ∧ Gate.toward 9 1 z g=true ∧
      f.testBit 4=a ∧ f.testBit 9=(a && v) ∧ f.testBit 5=true ∧ g.testBit 4=true :=
  by decide +kernel

theorem Ready.slot (h : Ready x s a v) :
    run x 3 (s+5)=a ∧ run x 3 (s+10)=(a && v) ∧
    run x 3 (s+6)=true ∧ run x 9 (s+5)=true := by
  obtain ⟨i,g⟩ := h.full
  obtain ⟨f,j,w⟩ := pins a v i
  have r := (g.play f (by decide)).2
  have z := (g.play j (by decide)).2
  rw [show s+5=s+1+↑(4:Nat) by omega,show s+10=s+1+↑(9:Nat) by omega,
      show s+6=s+1+↑(5:Nat) by omega,r.read (by decide),r.read (by decide),
      r.read (by decide),z.read (by decide)]
  exact w

theorem Seed.lead (h : Seed x b a v) (e : Bool) :
    let y := path x (b-41) e
    read y (b-41) 19=(source a (v ^^ e) 19).tape ∧
    read y (b-41) 20=(source a (v ^^ e) 20).tape := by
  obtain ⟨f,j,w,g⟩ := (h.ready e).slot
  have z := (h.ready e).write.2
  change nineteen (run (frontRow x (b-41) e) 3) (b-41)=_ ∧
    twenty (run (frontRow x (b-41) e) 9) (b-41)=_
  rw [nineteen,twenty,f,j,w,g,z]
  cases a <;> cases v <;> cases e <;> exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
