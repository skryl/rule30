import Rule30.QueueDialQuintPin

/-! Two adjacent child pins can be toggled independently. Both modified values propagate with no later interventions. -/
namespace Rule30.Penta.Dial.Quint
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}

def change (x : Row) (d : Bool) (i : Int) := if d then Recurrent.toggle x i else x
def first (x : Row) (j : Nat) (d : Bool) := change (run x (clock j)) d (site j)
def second (x : Row) (j : Nat) (d e : Bool) := change (run (first x j d) 234) e (site (j+1))
def answer (x : Row) (j : Nat) (d e : Bool) (k : Nat) :=
  run (second x j d e) (clock k-clock (j+1)) (site k)

def next (x : Row) (j : Nat) (d : Bool) :=
  if d then edited (atStage x j) else hop (atStage x j)

theorem nextReady (h : Ready x a b) (j : Nat) (d : Bool) :
    Ready (next x j d) (pick b a j) (pick a b j ^^ d) := by
  have p := swap (phases h j)
  cases d
  · simpa only [next,Bool.false_eq_true,if_false,Bool.xor_false] using p.2.1
  simpa only [next,if_true,Bool.xor_true] using p.2.2

theorem displacement (x : Row) (j : Nat) (d : Bool) (t : Nat) (i : Int) :
    run (next x j d) t i=run (first x j d) (223+t) (i-108*↑(j+1:Nat)) := by
  cases d
  · rw [next,if_neg (by decide),←advance,first,change,if_neg (by decide)]
    unfold atStage stepBy Recurrent.frame clock
    rw [Recurrent.translate,←run_add,←run_add]
    congr 1 <;> omega
  rw [next,if_pos rfl]
  unfold edited alternative resume stepBy Recurrent.frame
  rw [afterFlip,Recurrent.translate,←run_add,Recurrent.translate,←run_add,
      Recurrent.translate,←run_add,Recurrent.translate]
  rw [first,change,if_pos rfl,flip]
  congr 1 <;> omega

theorem again (x : Row) (j : Nat) (d e : Bool) :
    first (next x j d) 0 e=fun i => second x j d e (i-108*↑(j+1:Nat)) := by
  funext i
  rw [first,second,show clock 0=11 by rfl,change,change]
  split
  · rw [Recurrent.toggle,Recurrent.toggle,site,site,displacement]
    split <;> split <;> first | rfl | omega
  exact displacement _ _ _ _ _

theorem twice (x : Row) (j t : Nat) (d e : Bool) :
    answer x j d e (j+2+t)=read (next (next x j d) 0 e) t := by
  rw [answer,read,displacement,again,Recurrent.translate]
  unfold clock site
  congr 1 <;> omega

theorem independent (h : Ready x a b) (j k : Nat) (d e : Bool) (l : j+1<k) :
    answer x j d e k=(read x k ^^ if j%2=k%2 then d else e) := by
  let t := k-j-2
  have f : k=j+2+t := by unfold t;omega
  have g : Ready (next (next x j d) 0 e) (pick a b j ^^ d) (pick b a j ^^ e) :=
    nextReady (nextReady h j d) 0 e
  rw [f,twice,pin g,pin h]
  unfold pick
  split <;> split <;> split <;> split <;> first | rfl | omega

end Rule30.Penta.Dial.Quint
