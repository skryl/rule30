import Rule30.CanalBallotReleaseSource

/-! Fixed literal readings through the generated head and retained
symbol. The three input sites carry no precomputed predicate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
open Pending (Seed path wires bank window projected branch prior)
open Meter.Thirteen.Cycle (slot)
open Compass.Pulse (Word)
set_option Elab.async false

def early (g : Fin 75 → Bool) (k : Nat) : Word :=
  let (p,q,c,z) := wires g k
  [!p,!q,z,q,c,!p,q,z,z,!c,p].drop k ++
    slot (decide (0<k) && !p) z ++ slot (decide (1<k) && !q) (!z) ++
    slot (decide (3<k) && q) z ++ slot (decide (4<k) && c) (!z) ++
    slot (decide (5<k) && !p) z ++ slot (decide (5<k) && !p) (!z) ++
    slot (decide (6<k) && q) z ++ slot (decide (9<k) && !c) z

def generatedTape (g : Fin 75 → Bool) : Nat → Word
  | 11 => slot (!g 40) (g 40) ++ [g 56,!g 57] ++ slot (!g 40) (!g 46) ++
    [!g 51] ++ slot (!g 56) (g 40)
  | 12 => slot (!g 39) (g 40) ++ slot (g 37) (!g 45) ++ slot (g 45) (!g 58) ++
    [!g 47,g 47] ++ slot (!g 41) (!g 43)
  | 13 => slot (!g 42) (!g 43) ++ slot (g 36) (g 43) ++ [!g 43,g 42] ++
    slot (g 49) (g 40)
  | 14 => slot (g 42) (!g 39) ++ slot (!g 47) (g 39) ++ [g 45] ++
    slot (g 51) (!g 45) ++ slot (g 36) (!g 48)
  | 15 => slot (g 48) (g 40) ++ [g 64] ++ slot (!g 62) (g 38) ++
    [!g 46] ++ slot (g 46) (g 40)
  | 16 => slot (!g 39) (!g 40) ++ [g 40] ++ slot (!g 40) (g 41) ++ slot (!g 32) (g 43)
  | 17 => [!g 39] ++ slot (!g 30) (g 40)
  | 18 => slot (g 35) (g 38) ++ [g 33] ++ slot (!g 33) (g 37)
  | 19 => [!g 17] ++ slot (g 29) (g 1)
  | 20 => slot (g 26) (g 26) ++ slot (!g 74 && !g 15) (g 1)
  | 21 => slot (g 28) (g 28) ++ [g 0,g 1]
  | 22 => slot (g 27) (g 2) ++ [g 0] ++ slot (g 27) (g 2)
  | 23 => [g 0] ++ slot (g 26) (!g 26)
  | 24 => slot (g 18 && !g 51) (g 51) ++ [g 0,g 2]
  | 25 => slot (g 12 && !g 52) (g 52) ++ [g 3]
  | k => early g k

def tick : Nat → Nat
  | 19 => 56 | 21 => 67 | 22 => 70 | 23 => 73 | 24 => 131 | 25 => 266 | k => Pending.tick k

def sample (y : Nat → Row) (b : Int) (k : Nat) :=
  generatedTape (window (y (tick k)) b) k

variable {x : Row} {b : Int} {p q c u v : Bool} {k : Nat}

set_option maxHeartbeats 10000000
set_option maxRecDepth 4600

private theorem batch (p q c : Bool) : ∀ i : Fin 19,
    let z := Gate.advance (tick i.val) 12 (bank p q c)
    Gate.toward (tick i.val) 12 (bank p q c) z=true ∧
    generatedTape (fun j => z.testBit j.val) i.val=(current p q c i.val).tape := by
  cases p <;> cases q <;> cases c <;> decide +kernel

def secondSlot (p q c u : Bool) := Gate.advance 3 65 (prior p q c u)

theorem returned : ∀p q c u : Bool,
    Gate.toward 3 65 (prior p q c u) (secondSlot p q c u)=true ∧
    generatedTape (fun i => (secondSlot p q c u).testBit i.val) 19 =
      (first p q c u).tape ∧
    (secondSlot p q c u).testBit 17=Pending.head p q u ∧
    (secondSlot p q c u).testBit 29=Pending.wait p q c := by decide +kernel

theorem aligned (h : Seed x b p q c) (u : Bool) :
    Gate.Match (run (Pending.branch x (b-41) u) 3) (b-41) 515 68 (secondSlot p q c u) :=
  ((h.edited u).play (returned p q c u).1 (by decide)).2

theorem both (h : Seed x b p q c) (u v : Bool) :
    path x (b-41) u v 56 (b-23)=Pending.head p q u ∧
    path x (b-41) u v 56 (b-11)=Pending.wait p q c := by
  rw [show b-23=b-41+1+↑(17:Nat) by omega,show b-11=b-41+1+↑(29:Nat) by omega,
    path,if_neg (by decide),if_pos (by decide)]
  rw [(aligned h u).read (by decide),(aligned h u).read (by decide)]
  exact (returned p q c u).2.2

theorem boot (h : Seed x b p q c) (u v : Bool) (l : k<20) :
    sample (path x (b-41) u v) b k=(expected p q c u v k).tape := by
  by_cases j : k<19
  · have a : tick k<53 := (show ∀i : Fin 19,tick i.val<53 by decide) ⟨k,j⟩
    obtain ⟨f,g⟩ := batch p q c ⟨k,j⟩
    have r := (h.begin.play f (by dsimp;omega)).2
    rw [sample,path,if_pos a,projected r (by dsimp;omega),expected,if_pos j]
    exact g
  rw [show k=19 by omega]
  change generatedTape (window (run (Pending.branch x (b-41) u) 3) b) 19=(first p q c u).tape
  rw [projected (aligned h u) (by decide)]
  exact (returned p q c u).2.1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
