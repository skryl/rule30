import Rule30.BobbinRelayRailTwentyThreeArrayRun

/-!
Choose an arbitrary sequence of bits. Initially bit i lives at
−5−372i. Read it after n clock cycles at 23n−5−372i. Finite data
have the same period-299 east and the same period-372 west. A local
replacement at a cycle boundary affects just its addressed block on
all subsequent cycle boundaries.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 512

def board (p : Int) (a : Data) : Row := fun i =>
  if p≤i then base.testBit (298-(i-p).toNat%299)
  else let r := (p-1-i).toNat; (tile (a (r/372))).testBit (r%372)

def wordAt (x : Row) (p : Int) (i : Nat) := x (p-372*↑i-5)

variable {x : Row} {p : Int} {a : Data}

theorem load (p : Int) (a : Data) : mounted (board p a) p a := by
  constructor
  · intro i k hk
    rw [western,board,if_pos (by omega),
      show 298-(p+299*(↑i+1)-1-↑k-p).toNat%299=k by omega]
  intro i k hk
  rw [western,board,if_neg (by omega)]
  dsimp only
  rw [show (p-1-(p-372*↑i-1-↑k)).toNat/372=i by omega,
    show (p-1-(p-372*↑i-1-↑k)).toNat%372=k by omega]

theorem unique (h : mounted x p a) : x=board p a := by
  funext j
  rw [board];split
  · let i := (j-p).toNat/299
    let k := 298-(j-p).toNat%299
    have z := h.east i k (by unfold k;omega)
    rw [western,show p+299*(↑i+1)-1-↑k=j by unfold i k;omega] at z
    exact z
  let i := (p-1-j).toNat/372
  let k := (p-1-j).toNat%372
  have z := h.west i k (by unfold k;omega)
  rw [western,show p-372*↑i-1-↑k=j by unfold i k;omega] at z
  exact z

theorem orbit (p : Int) (a : Data) (n : Nat) :
    run (board p a) (23*n)=board (p+↑(23*n:Nat)) (fun i => phase (a i) n) :=
  unique (cycle (load _ _) n)

theorem readout (p : Int) (a : Data) (i n : Nat) :
    wordAt (run (board p a) (23*n)) (p+↑(23*n:Nat)) i=phase (a i) n :=
  read (load _ _) i n

def store (s : List Bool) : Data := fun i => s[i]?.getD false

theorem finite (p : Int) (s : List Bool) :
    (∀j, p≤j → board p (store s) (j+299)=board p (store s) j) ∧
    ∀j, j<p-372*↑s.length → board p (store s) j=board p (fun _ => false) j ∧
      board p (store s) (j-372)=board p (store s) j := by
  constructor
  · intro j h
    simp only [board,if_pos h,if_pos (by omega : p≤j+299)]
    rw [show (j+299-p).toNat%299=(j-p).toNat%299 by omega]
  intro j h
  have e (q : Int) (l : q<p-372*↑s.length) : store s ((p-1-q).toNat/372)=false := by
    rw [store,List.getElem?_eq_none (by omega)];rfl
  simp only [board,if_neg (by omega : ¬p≤j),if_neg (by omega : ¬p≤j-372),e j h,e (j-372) (by omega)]
  rw [show (p-1-(j-372)).toNat%372=(p-1-j).toNat%372 by omega]
  exact ⟨trivial,rfl⟩

def set (a : Data) (i : Nat) (b : Bool) : Data := fun k => if k=i then b else a k

def replace (x : Row) (p : Int) (i : Nat) (b : Bool) : Row := fun j =>
  if p-372*↑i-372≤j ∧ j<p-372*↑i then (tile b).testBit (p-372*↑i-1-j).toNat else x j

theorem edited (h : mounted x p a) (i : Nat) (b : Bool) :
    replace x p i b=board p (set a i b) := by
  rw [unique h]
  funext j
  rw [replace,board,board]
  by_cases l : p≤j
  · rw [if_pos l,if_pos l,if_neg (by omega)]
  rw [if_neg l,if_neg l]
  dsimp only [set]
  split
  · rw [if_pos (by omega),show (p-372*↑i-1-j).toNat=(p-1-j).toNat%372 by omega]
  rw [if_neg (by omega)]

theorem continued (h : mounted x p a) (i : Nat) (b : Bool) (k n : Nat) :
    wordAt (run (replace x p i b) (23*n)) (p+↑(23*n:Nat)) k=
      phase (if k=i then b else a k) n := by
  rw [edited h,readout];rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
