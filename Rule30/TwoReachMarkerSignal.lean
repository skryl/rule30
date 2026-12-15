import Rule30.TwoReachMarkerSource

/-!
A horizon-free input. The common two-command header reads a
single entry bit. A dense tape gives a 195-tick pair clock. The
separated tape gives one disjoint initial band per command.
-/
namespace Rule30.Two.Reach.Marker
open Feedback.Five (State eval packet compose)
open Feedback.Five.Serial (Input words)
open Feedback.Five
open First
open Recurrent (frame toggle)

def stream (x y : Nat) : Input := fun j =>
  if j<2 then decide (j=1) else feed false x y (j-2)
def index (n : Nat) := 2+duration n
def position (separate : Bool) (j : Nat) := if separate then Serial.position j else j
def time (separate : Bool) (j : Nat) := 39*position separate j
def site (separate : Bool) (j : Nat) : Int := -18*(position separate j:Int)
def input (separate : Bool) (f : Input) (s : State) :=
  if separate then Serial.start f s else Dense.row f s

def board (a v : Bool) (x y : Nat) := input a (stream x y) (pack v true)
def sample (a v : Bool) (x y n : Nat) : Row := fun j =>
  run (board a v x y) (time a (index n)) (site a (index n)+j)

theorem high (x y j : Nat) :
    stream x y j=true ↔ j=1 ∨ j=5*x+4 ∨ j=5*y+5 := by
  unfold stream feed left right
  split <;> simp only [decide_eq_true_eq,Bool.false_eq_true,if_false] <;> omega

theorem shape (x y n : Nat) : words (stream x y) (index n)=[false,true]++moves x y n := by
  have d : Dense.drop (stream x y) 2=feed false x y := by
    funext j
    rw [Dense.drop,stream,if_neg (by omega),show 2+j-2=j by omega]
  rw [index,Dense.words_join,d];rfl

theorem action (v : Bool) (x y n : Nat) :
    eval (words (stream x y) (index n)) (pack v true)=level v x y n := by
  rw [shape,compose,header,counter]

theorem visit (a : Bool) (f : Input) (s : State) (j : Nat) :
    let r := frame (input a f s) (3*position a j)
    r (-1)=f j ∧ Packet.Has r 0 8 (packet (eval (words f j) s)) := by
  cases a
  · exact ⟨(Dense.visit f s j).1,(Dense.visit f s j).2.data⟩
  exact Serial.visit f s j

theorem launch (a v : Bool) (x y j : Nat) :
    run (board a v x y) (time a j) (site a j-1)=true ↔ j=1 ∨ j=5*x+4 ∨ j=5*y+5 := by
  have h := (visit a (stream x y) (pack v true) j).1
  rw [frame,show 13*(3*position a j)=time a j by unfold time;omega,
    show (-1:Int)-6*↑(3*position a j:Nat)=site a j-1 by unfold site;omega] at h
  rw [board,h,high]

theorem bit (a v : Bool) (x y n j : Nat) (h : j<8) :
    sample a v x y n j=(packet (level v x y n)).testBit j := by
  have f := ((visit a (stream x y) (pack v true) (index n)).2 j h).symm
  rw [action,frame,show 13*(3*position a (index n))=time a (index n) by unfold time;omega,
    show 0+(j:Int)-6*↑(3*position a (index n):Nat)=site a (index n)+j by unfold site;omega] at f
  exact f

theorem answer (a v : Bool) (x y n : Nat) :
    let z := sample a v x y n
    z 7=ready v x y n ∧ (z 7=true → z 4=verdict v x y) := by
  dsimp only
  rw [show (7:Int)=↑(7:Nat) by rfl,show (4:Int)=↑(4:Nat) by rfl,
    bit _ _ _ _ _ _ (by decide),bit _ _ _ _ _ _ (by decide)]
  exact physical _ _ _ _

theorem exits (a v : Bool) (x y n : Nat) :
    let s := Source.runPairs (Source.start v x y) n
    let z := sample a v x y n
    (z 7=true ↔ s.pc=8 ∨ s.pc=9) ∧
    (z 7=true ∧ z 4=true ↔ stopped Source.table s) := by
  obtain ⟨d,r⟩ := answer a v x y n
  dsimp only
  refine ⟨(congrArg (·=true) d).to_iff.trans (Source.label v x y n).1.symm,?_⟩
  rw [Source.halt,←d]
  exact and_congr_right (fun h => by rw [r h])

theorem changed (a v : Bool) (x y : Nat) :
    toggle (board a v x y) 7=board a (!v) x y := by
  funext j
  by_cases e : j=7
  · subst j
    cases v <;> cases a <;> rfl
  rw [toggle,if_neg e]
  have eq (k : Fin 8) (h : k.val≠7) :
      (packet (pack v true)).testBit k.val=(packet (pack (!v) true)).testBit k.val := by
    decide +revert +kernel
  unfold board input
  split <;> simp only [Serial.start,Dense.row]
  all_goals
    split
    · rfl
    split
    · exact eq ⟨j.toNat,by omega⟩ (by simp only;omega)
    rfl

theorem linear (n : Nat) :
    time false (index n)=195*n+156 ∧ site false (index n)= -90*(n:Int)-72 := by
  simp only [time,site,position,Bool.false_eq_true,if_false,index,duration]
  omega

end Rule30.Two.Reach.Marker
