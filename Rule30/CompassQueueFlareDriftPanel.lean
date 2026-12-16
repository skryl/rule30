import Rule30.CompassQueueFlareDrift

/-! Four moving bits on one row and the instantaneous stationary clock level decode the entire tape. The finite reader checks begin with the same patch translated by any number of stations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

def pack (x y b a : Bool) := x.toNat+2*y.toNat+4*b.toNat+8*a.toNat
def key (x : Row) (s : Int) := pack (x (s-13)) (x (s-11)) (x s) (x (s+1))
def scan (z : Nat) := pack (z.testBit 0) (z.testBit 2) (z.testBit 13) (z.testBit 14)

def count (p : Bool) (v : Nat) :=
  if p then match v with
    | 8 | 12 | 14 => 2
    | 10 => 0
    | _ => 1
  else match v with
    | 11 | 15 | 3 | 7 => 2
    | 10 | 5 => 0
    | 4 => 3
    | _ => 1

def head (p : Bool) (v : Nat) :=
  if p then if count p v=2 then v.testBit 2 && !v.testBit 1 else !v.testBit 2
  else match count p v with
    | 2 => !v.testBit 3
    | 3 => v.testBit 0
    | _ => v.testBit 2
def tape (p : Bool) (v : Nat) : List Bool := match count p v with
  | 0 => []
  | 1 => [head p v]
  | 2 => [head p v,if p then v.testBit 1 else v.testBit 2]
  | _ => [head p v,v.testBit 1,v.testBit 2]
def decode (p : Bool) (v : Nat) : Duet.Cfg := ⟨if p then (1:Duet.Phase) else (0:Duet.Phase),tape p v⟩
def view (x : Row) (s : Int) := decode (x 2) (key x s)
def wait (p : Bool) := if p then 285 else 1
def stamp (j : Nat) := 286*(j/2)+j%2
def source (a b : Bool) (j : Nat) := iterateSource CTS.next (Duet.start a b) j
def sample (n : Nat) (a b : Bool) (j : Nat) :=
  view (run (board n a b) (stamp j)) (rail n+↑(stamp j))

def packet (a b : Bool) := Center.Reverse.word (board 0 a b) 584 1731
def result (a b : Bool) (j : Nat) := scan (Packet.evolve (packet a b) (stamp j))

theorem window (n : Nat) (a b : Bool) :
    Packet.Has (board n a b) (rail n-13) 1731 (packet a b) := by
  intro i hi
  rw [packet,Center.word_bit _ _ hi,literal,literal]
  have e : rail 0=597 := by decide
  rw [e]
  by_cases g : i=14
  · subst i;rw [if_pos (by decide),if_pos (by omega)]
  rw [if_neg (by omega),if_neg (show rail n-13+↑i≠rail n+1 by omega)]
  by_cases h : i=13
  · subst i;rw [if_pos (by decide),if_pos (by omega)]
  rw [if_neg (by omega),if_neg (by omega),bare,bare]
  exact same (by unfold rail lap;omega)

theorem observe (n : Nat) (a b : Bool) {j : Nat} (l : stamp j≤858) :
    key (run (board n a b) (stamp j)) (rail n+↑(stamp j))=result a b j := by
  have q := (window n a b).after (stamp j) (m:=15) (by omega)
  rw [key,result,scan,q 0 (by decide),q 2 (by decide),q 13 (by decide),q 14 (by decide)]
  congr 2 <;> omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 120000000 in
theorem panel : ∀ a b : Bool,∀ j : Fin (Duet.commands a b+1),
    let p := decide (j.val%2=1)
    let v := result a b j.val
    stamp j.val≤858 ∧ Duet.Matches (decode p v) (source a b j.val) ∧
    ((source a b j.val).tape≠[] → (source a b j.val).tape.head?=some (head p v)) := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift
