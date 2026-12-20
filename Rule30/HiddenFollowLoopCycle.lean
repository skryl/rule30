import Rule30.HiddenFollowLoopClock
import Rule30.HiddenSparkStation

/-!
Eleven read-modify-writes compose with no intervening ticks. The
same fixed cycle runs forever on the activated tape, advancing ten
physical sites west per 68 ticks. At the eighth gate the existing
seven-cell marker appears eight sites east of the address.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {x : Row} {j : Int} {a : Data} {i t : Nat}

def line (j : Int) (i : Nat) := j-156+↑(ray i)

theorem link (h : Warm x j a) (l : i<11) :
    (op i).Live (frame x (phase i)) (line j (i+1)) ∧
    frame x (phase i) (line j i)=address (a 0) (a 1) i := by
  obtain ⟨u,_,r,_⟩ := timing ⟨_,l⟩
  obtain ⟨q,p,v⟩ := gates (a 0) (a 1) ⟨_,l⟩
  dsimp only at u r q p v
  have g := region h u (adequate (a 0) ⟨i,l⟩)
  have z : Strip (frame x (phase i)) (line j (i+1)) (2*(op i).delay+1)
      (data (a 0) (a 1) i) := cone g _ _ q
  refine ⟨Gate.sound v z,?_⟩
  rw [show line j i=line j (i+1)+↑(op i).address by unfold line;omega]
  exact (z _ (Nat.lt_succ_of_le v.2.1)).trans p

def cell (x : Row) (t : Nat) (j : Int) (i : Nat) :=
  frame x (t+phase i) (line j i)

def stage (x : Row) (t : Nat) (j : Int) (i : Nat) :=
  (op i).Live (frame x (t+phase i)) (line j (i+1))

theorem write (h : stage x t j i) (l : i<11) :
    let k := line j (i+1)
    let y := frame x (t+phase i)
    cell x t j (i+1) =
      (y k ^^ select (cell x t j i) ((op i).leftBit y k) ((op i).rightBit y k)) := by
  obtain ⟨_,u,r,_⟩ := timing ⟨_,l⟩
  dsimp only at u r
  dsimp only [cell]
  rw [←u,←Nat.add_assoc,Ruler.add _ _ (op i).delay,Gate.Live.write h,Gate.result,
    show line j (i+1)+↑(op i).address=line j i by unfold line;omega]

theorem active (h : Warm (frame x t) j a) (l : i<11) :
    stage x t j i ∧ cell x t j i=address (a 0) (a 1) i := by
  rw [stage,cell,Ruler.add]
  exact link h l

theorem close (x : Row) (t : Nat) (j : Int) :
    cell x t j 11=cell x (t+68) (j-78) 0 := by
  rw [cell,cell,show phase 11=80 by rfl,show phase 0=12 by rfl,
    show t+80=t+68+12 by omega,line,line,show ray 11=60 by rfl,show ray 0=138 by rfl,
    show j-156+↑(60:Nat)=j-78-156+↑(138:Nat) by omega]

theorem marked (h : Warm (frame x t) j a) :
    HiddenBeacon.Word (run x (t+phase 7)) (line j 7+↑(t+phase 7)+8) := by
  obtain ⟨k,l,w⟩ := (h.strip 50 (by decide)).2
  obtain ⟨m,e⟩ := HiddenSpark.shows _ ⟨k,l⟩
  dsimp only at m e
  rw [←Ruler.add] at w
  intro z lz
  rw [←e,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true lz,Bool.true_and,
    show phase 7=50 by rfl,line,show ray 7=91 by rfl,
    show j-156+↑(91:Nat)+↑(t+50:Nat)+8+↑z=j-78+↑(21+z:Nat)+↑(t+50:Nat) by omega,←frame]
  exact w _ (by omega)

def anchor (n : Nat) : Int := -78*(n:Int)

theorem passage (a : Data) (n : Nat) :
    Warm (frame (row a true) (Relay.time n)) (anchor n) (fun k => a (k+n)) := by
  have g := (armed a).wake.travel n
  rw [←Ruler.add,show 68+68*n=Relay.time n by unfold Relay.time;omega,
    show (0:Int)-78*↑n=anchor n by unfold anchor;omega] at g
  exact g

theorem cycle (a : Data) (n : Nat) (l : i<11) :
    stage (row a true) (Relay.time n) (anchor n) i ∧
    cell (row a true) (Relay.time n) (anchor n) i=address (a n) (a (n+1)) i := by
  simpa only [Nat.zero_add,Nat.add_comm 1 n] using active (passage a n) l

theorem next (a : Data) (n : Nat) :
    cell (row a true) (Relay.time n) (anchor n) 11 =
      cell (row a true) (Relay.time (n+1)) (anchor (n+1)) 0 := by
  rw [close,show Relay.time n+68=Relay.time (n+1) by unfold Relay.time;omega,
    show anchor n-78=anchor (n+1) by unfold anchor;omega]

end Rule30.HiddenFollow.Loop
