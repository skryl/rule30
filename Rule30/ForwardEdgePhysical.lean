import Rule30.ForwardEdgeBook

/-!
The first trip actually changes a payload ray. A zero changes the
second free payload ray first, while a one changes the first. At
the two physical observations all earlier payload rays agree.
The second trip leaves even the newly written digit intact.
-/
namespace Rule30.ForwardEdge
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (data budget panel launch code)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk level scale date coast)
open ForwardLocal (now rate within total)

def gain (v : Bool) := if v then 22 else 20
def rank (k : Nat) (v : Bool) := if v then k+1 else k+2

def snap (p : Program) (O : Nat) (x : Desk) :=
  frame ((panel p).stream (O+x.time)) x.lag

def compare (d : Nat) (z : Port) (t u : Nat) := literal d z t ^^ literal d z u

variable {p : Program} {O n : Nat} {z : Edge} {w : Word} {x : Desk}

theorem actual (p : Program) (w : Word) (x : Desk) :
    snap p (launch 0 w) x=frame ((code p).row w) (now (data p).length x) := by
  rw [snap,Queue.encoded,now,Ruler.add]
  exact congrArg (fun r => frame r x.lag) ((panel p).clock (launch 0 w) x.time).symm

theorem odd (p : Program) (O j m d : Nat) (x : Desk) (g : m%2=1) :
    Rightmost (snap p O (coast d x (x.time+2^j*m))) (snap p O x) ((panel p).tap j) := by
  let q := panel p
  have h : Rightmost (q.stream (O+x.time+2^j*m)) (q.stream (O+x.time)) (q.tap j) := by
    refine ⟨?_,q.periodic _ _ _⟩
    rw [q.stride,decide_eq_true g,Bool.xor_true]
    simp
  simp only [snap,coast,←Nat.add_assoc]
  exact Ruler.front h _

theorem payload (p : Program) (O d k : Nat) (v : Bool) (x : Desk) :
    Rightmost (snap p O (coast d x (x.time+gain v*2^k))) (snap p O x)
      ((panel p).tap (rank k v)) := by
  cases v
  · rw [show gain false*2^k=2^(k+2)*5 by rw [gain,if_neg (by decide),Nat.pow_add,show 2^2=4 from rfl];omega]
    exact odd p O _ _ d x (by decide)
  rw [show gain true*2^k=2^(k+1)*11 by rw [gain,if_pos rfl,Nat.pow_succ];omega]
  exact odd p O _ _ d x (by decide)

theorem retained (p : Program) (O d k : Nat) (x : Desk) :
    Rightmost (snap p O (coast d x (x.time+96*2^k))) (snap p O x)
      ((panel p).tap (k+5)) := by
  rw [show 96*2^k=2^(k+5)*3 by rw [Nat.pow_add,show 2^5=32 from rfl];omega]
  exact odd p O _ _ d x (by decide)

theorem Track.readback (h : Track p O z n w) (e : O+x.time=date n w) (v : Bool) :
    let d := (data p).length
    let t := x.time+gain v*scale n w
    compare d z.port (now d x) (now d (coast d x t))=v := by
  obtain ⟨i,j⟩ := h.before e
  have g := payload p O (data p).length (level n w) v x
  let t := x.time+gain v*scale n w
  let y := coast (data p).length x t
  have u : x.time≤y.time := Nat.le_add_right ..
  have l : now (data p).length x≤now (data p).length y :=
    Nat.add_le_add_right (within _ u) _
  have m : literal (data p).length z.port (now (data p).length x)=
      snap p O x ((panel p).tap (level n w+1)) := At.value h i (Nat.le_of_lt j)
  have r : literal (data p).length z.port (now (data p).length y)=
      snap p O y ((panel p).tap (level n w+1)) :=
    At.value h (Nat.le_trans i u) (Nat.le_trans (Nat.le_of_lt j) l)
  change (literal _ _ _ ^^ literal _ _ (now (data p).length y))=v
  rw [m,r]
  change Rightmost (snap p O y) (snap p O x) ((panel p).tap (rank (level n w) v)) at g
  cases v
  · rw [g.2 _ ((panel p).decreasing (by simp [rank])),Bool.xor_self]
  rw [rank,if_pos rfl] at g
  rw [Bool.eq_not_of_ne g.1]
  simp

end Rule30.ForwardEdge
