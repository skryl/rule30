import Rule30.MovingReelHornReceiver

/-!
Diagnostic only. The first generated high of the third station is
sensitive at all four possible input phases. Each single-cell edit
has a finite first report, independent of the entire remaining input.
-/
namespace Rule30.MovingReel.Horn
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (wall)
open Rotor.Front.Pair.Compass.Growth (replace)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open Sieve (push Tip cell site flip)
open Sand (Difference)
open Center.Reverse (word)
open Packet (Has evolve)

def localIndex (i : Fin 4) := (6-i.val%4)%4
def wait (i : Fin 4) := 11*localIndex i+9
def delay : Fin 4 → Nat
  | ⟨0,_⟩ => 15
  | ⟨1,_⟩ => 80
  | ⟨2,_⟩ => 13
  | _ => 30

def template (i : Fin 4) : Row := fun j=>
  if j<6 then cell (some i) wall (5-j).toNat 0 else wall j
def plate (i : Fin 4) := word (template i) (-102) 204
def edited (i : Fin 4) := evolve (plate i) (wait i) ^^^ (2^(89-wait i))
def edge (i : Fin 4) : Int := 102-↑(wait i)

variable {y : Row} {i : Fin 4} {j : Int}

theorem isolated (a : Tip y) (i : Fin 4) (h : -116<j) :
    push (some i) y j=push (some i) wall j := by
  by_cases e : push (some i) y=push (some i) wall
  · rw [e]
  obtain ⟨k,q⟩ := Difference.rightmost (r:=5) (fun n g=>by
    rw [push,push,if_neg (by omega),if_neg (by omega)]) e
  apply q.2
  apply Int.not_le.mp;intro f
  have b : k≤5 := by
    apply Int.not_lt.mp;intro l
    exact q.1 (by rw [push,push,if_neg (by omega),if_neg (by omega)])
  by_cases l : -94≤k
  · have d := (q.move (5-k).toNat).1
    rw [show k+↑(5-k).toNat=site 0 by unfold site;omega,
      (cold (some i) y (t:=(5-k).toNat) (by change _≤99;omega)).1,
      (cold (some i) wall (t:=(5-k).toNat) (by change _≤99;omega)).1] at d
    apply d
    rw [cell,cell]
    split
    · rfl
    exact a _ (by decide) (by decide)
  have d := (q.move 99).1
  have l1 := below (some i) y (k+↑(99:Nat)) (by omega)
  have l2 := below (some i) wall (k+↑(99:Nat)) (by omega)
  exact d (l1.trans ((a _ (by omega) (by omega)).trans l2.symm))

theorem packed (a : Tip y) (i : Fin 4) : Has (push (some i) y) (-102) 204 (plate i) := by
  intro k l
  rw [plate,Center.word_bit _ _ l,isolated a i (by omega),template,push]
  split
  · rfl
  rw [Gauge.base,Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.periodic,wall]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem bounded (i : Fin 4) : wait i+delay i≤100 ∧ wait i≤42 := by
  decide +revert +kernel

theorem changed (a : Tip y) (i : Fin 4) :
    Has (flip (run (push (some i) y) (wait i)) (-13)) (-(edge i))
      (204-2*wait i) (edited i) := by
  have m := bounded i
  have p := (packed a i).after (wait i) (m:=204-2*wait i) (by omega)
  intro k l
  rw [edited,Nat.testBit_xor,Nat.testBit_two_pow,p k l,Sieve.flip,replace,edge,
    show -((102:Int)-↑(wait i))= -102+↑(wait i) by omega]
  split
  · rw [decide_eq_true (by omega)]
    simp_all
  rw [decide_eq_false (by omega)]
  simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem hits (i : Fin 4) :
    lit (Gauge.sample (edited i) (edge i) (delay i)) ∧
    ∀k : Fin 80,k.val<delay i → ¬lit (Gauge.sample (edited i) (edge i) k.val) := by
  unfold lit
  decide +revert +kernel

theorem edit (a : Tip y) (i : Fin 4) :
    Rotor.Front.Pair.Compass.Queue.Flare.first
      (flip (run (push (some i) y) (wait i)) (-13)) (delay i) := by
  have b := bounded i
  have c : delay i≤80 := (by decide : ∀j : Fin 4,delay j≤80) i
  have h := changed a i
  constructor
  · rw [Gauge.seen h (by unfold edge;omega) (by unfold edge;omega)]
    exact (hits i).1
  intro k l
  rw [Gauge.seen h (by unfold edge;omega) (by unfold edge;omega)]
  exact (hits i).2 ⟨k,by omega⟩ l

end Rule30.MovingReel.Horn
