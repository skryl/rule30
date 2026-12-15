import Rule30.CompassQueueFlareKeyToggle
import Rule30.CompassQueueFlareRelayResult

/-! A period-two raw header and a key that samples tap four.
The modified Queue has every tap and retains the entire upper ray
at every tick, including the approach to the opening. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open Pulse (Word)
open CTS (Program)
open Fast (Top Clock raw)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def program : Program where
  size := 3
  positive := by decide
  rules i := if i.val=2 then [false,true] else if i.val=0 then [true] else []

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=2 then [false,true] else if i.val=0 then [true] else []).length≤2
    split
    · decide
    split <;> decide

def upper (w : Word) := Ray.walk (27<<<7) (2*(launch 0 w%32)+1)
def top (t n : Nat) := Key.tap n-↑t
def dataRow (t n : Nat) (w : Word) : Row := fun i =>
  (upper w).testBit (i-top t n).toNat
def board (t n : Nat) (w : Word) := Key.load (dataRow t n w) t n false
def low (t n : Nat) := Key.address n-32*↑t-(37-71*↑t-47)%143

theorem opening (t n : Nat) (w : Word) : Key.Open (run (board t n w) t) n false :=
  Key.opens ..

theorem base (t n : Nat) (w : Word) : Base (board t n w) (low t n) 47 := by
  have h := Back.past (Key.base (opening t n w))
  intro i hi
  rw [h i (by unfold low at hi;omega)]
  exact same (by unfold low;omega)

theorem retained (t n : Nat) (w : Word) : Top (board t n w) (top t n) (upper w) := by
  intro i
  have s := Key.saved (dataRow t n w) t n false 0 (top t n+↑i) (by unfold top;omega)
  change board t n w (top t n+↑i)=dataRow t n w (top t n+↑i) at s
  rw [s,dataRow,show (top t n+↑i-top t n).toNat=i by omega]

set_option maxHeartbeats 1500000 in
private theorem checks : ∀ i : Fin 32,
    let u := Ray.walk (27<<<7) (2*i.val+1)
    Ray.walk u 2>>>7=u>>>7 ∧
    Ray.walk u 32=u ^^^ 1 ∧
    (List.ofFn fun j : Fin (raw program).length =>
      (Ray.walk u 1).testBit (7+1+j.val))=raw program ∧
    u<2^12 := by decide +kernel

def clock (t n : Nat) (w : Word) : Clock where
  x := board t n w
  d := top t n+↑(7:Nat)
  P := 2
  E := launch 0 w
  H := (retained t n w).returns (checks ⟨launch 0 w%32,by omega⟩).1
  B j := (top t n+↑(7:Nat)-inspect (low t n) (2^(1+j))).toNat
  L j := by
    have a := interior (low t n) (2^(1+j))
    have g : low t n≤top t n+↑(7:Nat) := by unfold low top Key.tap;omega
    rw [show 2*2^j=2^(1+j) by rw [Nat.pow_add],
      show top t n+↑(7:Nat)-↑(top t n+↑(7:Nat)-inspect (low t n) (2^(1+j))).toNat=
        inspect (low t n) (2^(1+j)) by omega]
    exact (base t n w).changed _

theorem tap (t n : Nat) (w : Word) : (clock t n w).tap 4=top t n :=
  (clock t n w).locate (retained t n w) 4 (checks ⟨launch 0 w%32,by omega⟩).2.1

theorem loaded (t n : Nat) (w : Word) : (clock t n w).Loaded program := by
  apply Eq.trans _ (checks ⟨launch 0 w%32,by omega⟩).2.2.1
  unfold Clock.table
  congr 1
  funext i
  change _=(Ray.walk (upper w) 1).testBit (7+1+i.val)
  rw [←(retained t n w).run 1 (7+1+i.val)]
  change frame _ 1 (top t n+↑(7:Nat)+1+↑i.val)=_
  congr 1
  omega

theorem blank (t n : Nat) (w : Word) (i : Int) (h : top t n+12≤i) : board t n w i=false := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=top t n+↑k := ⟨(i-top t n).toNat,by omega⟩
  rw [retained t n w k]
  have g : upper w<2^12 := (checks ⟨launch 0 w%32,by omega⟩).2.2.2
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g (Nat.pow_le_pow_right (by decide) (by omega)))

theorem value (t n : Nat) (w : Word) (u : Nat) :
    run (board t n w) u (top t n+↑u)=(Ray.walk (upper w) u).testBit 0 := by
  have h := (retained t n w).run u 0
  rw [Int.natCast_zero,Int.add_zero] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
