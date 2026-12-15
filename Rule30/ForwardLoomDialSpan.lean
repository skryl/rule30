import Rule30.ForwardLoomDialOpposite

/-! Cut just after the raw frame that wrote the selected U.
Until its first bit becomes the head, all intervening commands
consume a common prefix and produce the same new suffix. -/
namespace Rule30.SparseTag.Ratio.Dial
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Depth (group)
open Strike (U)

def begin (m : Nat) := 14*(2*m+2)
def tail (n m : Nat) := group (3*(n+1)-(2*m+2))++[Duel.tag false]++Depth.arm (n+1) true
def waiting (n m : Nat) := inputs (tail n m)++stream (group (2*m+1))
def zeros : Bits := [false,false,false,false,false,false]
def prefixAt (n m k : Nat) := (waiting n m).drop k
def after (n m k : Nat) := zeros++Focus.batch program 0 ((waiting n m).take k)
def tape (n m k : Nat) (b : Bool) := prefixAt n m k++(b::after n m k)

variable (n : Nat) {m : Nat}

theorem width (l : m≤n) :
    begin m+(waiting n m).length=writer n m ∧ 42*(n+1)≤(waiting n m).length := by
  unfold waiting tail Depth.arm
  simp only [List.length_append,lineSize,Lift.widthIn,Depth.count,List.length_cons,List.length_nil]
  unfold begin writer size
  omega

theorem opening (l : m≤n) :
    atStep n (begin m)=CTS.initial program (waiting n m++true::zeros) := by
  have a : raw n true=inputs (group (2*m+2))++inputs (tail n m) := by
    change inputs (Depth.line (3*(n+1)) (n+1) false)=_
    have g : group (3*(n+1))=group (2*m+2)++group (3*(n+1)-(2*m+2)) := by
      rw [←Depth.add,show 2*m+2+(3*(n+1)-(2*m+2))=3*(n+1) by omega]
    rw [Depth.line,Depth.arm,g]
    simp only [tail,inputs,List.flatMap_append,List.append_assoc]
  have b := (load (group (2*m+2))).arrival (inputs (tail n m))
  rw [Lift.widthIn,Depth.count] at b
  unfold atStep state
  rw [a]
  refine b.trans ?_
  rw [Depth.add (2*m+1) 1,stream_append,waiting,List.append_assoc]
  rfl

theorem both {k : Nat} (u : k≤(waiting n m).length) (d : Bool) :
    At (CTS.initial program (waiting n m++d::zeros)) k=
      Focus.cfg program (3*k) (tape n m k d) := by
  have g := Focus.complete program ((waiting n m).take k)
    ((waiting n m).drop k++d::zeros)
  rw [←List.append_assoc,List.take_append_drop,Focus.address,List.length_take,
    Nat.min_eq_left u,List.append_assoc,List.cons_append] at g
  exact g

theorem current (l : m≤n) {k : Nat} (u : k≤(waiting n m).length) :
    atStep n (begin m+k)=Focus.cfg program (3*k) (tape n m k true) := by
  change At (CTS.initial program (raw n true)) (begin m+k)=_
  rw [plus]
  change At (atStep n (begin m)) k=_
  rw [opening n l]
  exact both n u true

theorem through {i j : Nat} (h : i≤j) :
    i+(atStep n i).tape.length≤j+(atStep n j).tape.length := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases l : i=j+1
    · rw [l];omega
    have g := ih (by omega)
    have d : (atStep n j).tape.length≤(atStep n (j+1)).tape.length+1 := by
      rw [atStep,atStep,Focus.Path.successor]
      cases z : (state program (raw n true) j).tape with
      | nil => simp
      | cons b v => cases b <;> simp [CTS.next,z]
    omega

theorem fits (l : m≤n) {k : Nat} (u : k≤(waiting n m).length) (b : Bool) :
    begin m+k+(tape n m k b).length<index n := by
  have a := (width n l).1
  have g := through n (by omega : begin m+k≤writer n m)
  obtain ⟨v,d,_,e⟩ := sourceWriter n l
  rw [current n l u,d] at g
  have w : (tape n m k b).length=(tape n m k true).length := by simp [tape]
  rw [w]
  exact Nat.lt_of_le_of_lt g e

end Rule30.SparseTag.Ratio.Dial
