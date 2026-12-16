import Rule30.CanalBallotPendingRoute

/-! Literal slot readings for the 13 original deletions and
the next six commands, by a common schedule for all eight words. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
open Meter.Thirteen.Cycle (slot)
open Compass.Pulse (Word)
set_option Elab.async false

def wires (g : Fin 75 → Bool) : Nat → Bool × Bool × Bool × Bool
  | 0 => (!g 41,g 42,g 49,g 40)
  | 1 => (g 40,!g 43,g 48,!g 39)
  | 2 => (g 44,!g 45,g 48,g 39)
  | 3 => (!g 45,!g 44,!g 47,!g 40)
  | 4 => (!g 43,g 44,!g 49,g 41)
  | 5 => (!g 42,g 48,g 50,g 38)
  | 6 => (g 42,g 45,!g 51,!g 41)
  | 7 => (!g 42,!g 46,!g 54,g 36)
  | 8 => (g 41,g 47,g 54,!g 39)
  | 9 => (!g 40,!g 47,g 57,g 34)
  | 10 => (!g 39,!g 55,!g 58,!g 40)
  | 11 => (g 40,!g 56,!g 57,g 41)
  | _ => (g 41,g 45,g 63,!g 36)

def early (g : Fin 75 → Bool) (k : Nat) : Word :=
  let (p,q,c,z) := wires g k
  [c,!q,z,p,q,z,!c,z,z,!p,c,z,!c].drop k ++
    slot (decide (0<k) && c) z ++ slot (decide (1<k) && !q) (!z) ++
    slot (decide (3<k) && p) z ++ slot (decide (4<k) && q) (!z) ++
    slot (decide (6<k) && !c) z ++ slot (decide (9<k) && !p) z ++
    slot (decide (10<k) && c) (!z)

def generatedTape (g : Fin 75 → Bool) : Nat → Word
  | 13 => slot (g 36) (g 43) ++ slot (g 49) (g 36) ++ [!g 43] ++
    slot (!g 36) (!g 36) ++ [g 49] ++ slot (!g 49) (!g 43)
  | 14 => slot (g 46) (g 29) ++ slot (!g 39) (g 46) ++ [!g 29,g 46] ++
    slot (!g 46) (g 29)
  | 15 => slot (!g 37) (!g 39) ++ slot (!g 37) (!g 39) ++ slot (g 37) (g 49) ++
    slot (!g 49) (!g 39) ++ [g 49] ++ slot (!g 49) (g 37)
  | 16 => slot (!g 41) (g 41) ++ slot (g 36) (g 41) ++ slot (g 36) (!g 41) ++
    slot (!g 32) (!g 32)
  | 17 => slot (g 34) (g 40) ++ slot (!g 39) (!g 30) ++ [!g 33]
  | 18 => slot (g 29) (!g 33) ++ [g 30]
  | 19 => [g 18] ++ slot (!g 45) (g 0)
  | 20 => if g 26 then (if g 74 then [] else [g 0] ++ slot (g 15) (g 1))
    else [g 1]
  | 21 => slot (g 25) (g 2) ++ slot (g 23) (g 1)
  | 22 => [g 14]
  | 23 => slot (g 14) (g 3)
  | k => early g k

def tick : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8
  | 8 => 9 | 9 => 12 | 10 => 13 | 11 => 14 | 12 => 16
  | 13 => 21 | 14 => 30 | 15 => 33 | 16 => 41 | 17 => 47 | 18 => 50
  | 19 => 53 | 20 => 64 | 21 => 65 | 22 => 92 | _ => 100

def window (x : Row) (b : Int) (i : Fin 75) := x (b-41+1+↑i.val)
def sample (y : Nat → Row) (b : Int) (k : Nat) :=
  generatedTape (window (y (tick k)) b) k

variable {x : Row} {b : Int} {p q c u v : Bool} {k n t z : Nat}

theorem projected (h : Gate.Match x (b-41) n t z) (l : 75≤n) :
    window x b=fun i : Fin 75 => z.testBit i.val := by
  funext i
  exact h.read (by omega)

set_option maxHeartbeats 9500000
set_option maxRecDepth 4200

private theorem batch (p q c : Bool) : ∀ i : Fin 19,
    let z := Gate.advance (tick i.val) 12 (bank p q c)
    Gate.toward (tick i.val) 12 (bank p q c) z=true ∧
    generatedTape (fun j => z.testBit j.val) i.val=(current p q c i.val).tape := by
  cases p <;> cases q <;> cases c <;> decide +kernel

theorem Seed.boot (h : Seed x b p q c) (u v : Bool) (l : k<19) :
    sample (path x (b-41) u v) b k=(expected p q c u v k).tape := by
  have a : tick k<53 := (show ∀i : Fin 19,tick i.val<53 by decide) ⟨k,l⟩
  obtain ⟨f,g⟩ := batch p q c ⟨k,l⟩
  have r := (h.begin.play f (by dsimp;omega)).2
  rw [sample,path,if_pos a,projected r (by dsimp;omega),expected,if_pos l]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
