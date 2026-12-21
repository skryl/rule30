import Rule30.BobbinLogicTailPrimeWave

/-! Use two different marker speeds on the 48-ray body. The first region
gives one extra pulse per pair of bodies to the last two labels. After
a fixed recoding, only label 3 gains the extra pulse. Both regions
can be repeated independently and the register bit is restored. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048


namespace Wave.Balance

abbrev Port := Fin 4

def tag (i : Port) : Trace :=
  match i with
  | 0 => digits "202121212120200212"
  | 1 => digits "200212200020202"
  | 2 => Wave.tag false
  | _ => Wave.tag true

def label (i : Port) : Fin 5 := ⟨i.val+1,by omega⟩

def recode : Port → Port
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | _ => 1

def init : List Tile := [2,1,1,0,0,1,0,0,1,0]
def joint : List Tile := [1,0,2,1,1,0,1,0,0,1,0]
def terminal : List Tile := [0,4,0,1,0,0,0,0]
def pair : List Tile := body ++ body

def start : Port → Nat
  | 0 => 10
  | 1 => 9
  | _ => 11

def speed (i : Port) := if i.val<2 then 5 else 6
def middle (i : Port) := if i=0 ∨ i=3 then 11 else 12
def signal (i : Port) := decide (i=1)

private def pathIntro0 : List Hop := [
    ⟨2,[(14,digits "221201212201221200")],digits "20020"⟩,
    ⟨1,[],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "20021220002020"⟩,
    ⟨1,[],digits "20020201222121"⟩,
    ⟨1,[],digits "200202000122020020"⟩,
    ⟨1,[],digits "202121212120200212"⟩]

private theorem checkIntro0 :
    valid (tag 0) (pattern (label 0)) init pathIntro0=true := by
  decide +kernel

private def pathIntro1 : List Hop := [
    ⟨2,[(14,digits "22120121220121")],digits "1222"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "2002020001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "12202"⟩,
    ⟨1,[],digits "12221"⟩,
    ⟨0,[],digits "200212200020202"⟩]

private theorem checkIntro1 :
    valid (tag 1) (pattern (label 1)) init pathIntro1=true := by
  decide +kernel

private def pathIntro2 : List Hop := [
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨1,[],digits "2002122012212002"⟩,
    ⟨2,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20021220002020"⟩,
    ⟨1,[],digits "20020201222121"⟩,
    ⟨1,[],digits "202121212201"⟩,
    ⟨1,[],digits "20021222120122"⟩,
    ⟨1,[],digits "2002020202122"⟩]

private theorem checkIntro2 :
    valid (tag 2) (pattern (label 2)) init pathIntro2=true := by
  decide +kernel

private def pathIntro3 : List Hop := [
    ⟨2,[(14,digits "22120121220122021212121")],digits "20012202021"⟩,
    ⟨1,[],digits "20021220012201"⟩,
    ⟨1,[],digits "20021220012201"⟩,
    ⟨1,[],digits "200202002122"⟩,
    ⟨1,[],digits "2021212220"⟩,
    ⟨1,[],digits "200212212121"⟩,
    ⟨1,[],digits "200202002122"⟩,
    ⟨1,[],digits "2021212220"⟩,
    ⟨1,[],digits "20021221212121"⟩,
    ⟨1,[],digits "20020200212212"⟩]

private theorem checkIntro3 :
    valid (tag 3) (pattern (label 3)) init pathIntro3=true := by
  decide +kernel

theorem passIntro (i : Port) :
    Trio.Panel (pattern (label i)) (tag i) (tape init) 184 (start i) := by
  match i with
  | 0 => exact verify checkIntro0
  | 1 => exact verify checkIntro1
  | 2 => exact verify checkIntro2
  | 3 => exact verify checkIntro3

private def pathFly0 : List Hop := [
    ⟨1,[],digits "1220"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "20021220002020"⟩,
    ⟨1,[],digits "20020201222121"⟩,
    ⟨1,[],digits "200202000122020020"⟩,
    ⟨1,[],digits "202121212120200212"⟩]

private theorem checkFly0 :
    valid (tag 0) (tag 0) pair pathFly0=true := by
  decide +kernel

private def pathFly1 : List Hop := [
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "2002020001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "12202"⟩,
    ⟨1,[],digits "12221"⟩,
    ⟨0,[],digits "200212200020202"⟩]

private theorem checkFly1 :
    valid (tag 1) (tag 1) pair pathFly1=true := by
  decide +kernel

private def pathFly2 : List Hop := [
    ⟨1,[],digits "20212201"⟩,
    ⟨1,[],digits "20021212121"⟩,
    ⟨1,[],digits "2002020202"⟩,
    ⟨1,[],digits "2021220121"⟩,
    ⟨1,[],digits "200212121212121"⟩,
    ⟨1,[],digits "2002020202122"⟩]

private theorem checkFly2 :
    valid (tag 2) (tag 2) pair pathFly2=true := by
  decide +kernel

private def pathFly3 : List Hop := [
    ⟨1,[],digits "2021212220"⟩,
    ⟨1,[],digits "200212212121"⟩,
    ⟨1,[],digits "200202002122"⟩,
    ⟨1,[],digits "2021212220"⟩,
    ⟨1,[],digits "20021221212121"⟩,
    ⟨1,[],digits "20020200212212"⟩]

private theorem checkFly3 :
    valid (tag 3) (tag 3) pair pathFly3=true := by
  decide +kernel

theorem passFly (i : Port) :
    Trio.Panel (tag i) (tag i) (tape pair) 96 (speed i) := by
  match i with
  | 0 => exact verify checkFly0
  | 1 => exact verify checkFly1
  | 2 => exact verify checkFly2
  | 3 => exact verify checkFly3

private def pathCross0 : List Hop := [
    ⟨1,[],digits "20021222120"⟩,
    ⟨1,[],digits "200202020"⟩,
    ⟨2,[(14,digits "22120121220122021202")],digits "20012202"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002020021"⟩,
    ⟨1,[],digits "200202001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "12202"⟩,
    ⟨1,[],digits "12221"⟩,
    ⟨0,[],digits "200212200020202"⟩]

private theorem checkCross0 :
    valid (tag (recode 0)) (tag 0) joint pathCross0=true := by
  decide +kernel

private def pathCross1 : List Hop := [
    ⟨1,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨1,[],digits "2002122012212002"⟩,
    ⟨2,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "20021220002020"⟩,
    ⟨1,[],digits "20020201222121"⟩,
    ⟨1,[],digits "200202000122020020"⟩,
    ⟨1,[],digits "202121212120200212"⟩]

private theorem checkCross1 :
    valid (tag (recode 1)) (tag 1) joint pathCross1=true := by
  decide +kernel

private def pathCross2 : List Hop := [
    ⟨1,[],digits "2002020002"⟩,
    ⟨1,[],digits "202121220"⟩,
    ⟨2,[(14,digits "22120121220122221200")],digits "2002020021"⟩,
    ⟨1,[],digits "200202001"⟩,
    ⟨1,[],digits "200202001220"⟩,
    ⟨1,[],digits "2021212121"⟩,
    ⟨1,[],digits "20021222120122"⟩,
    ⟨1,[],digits "2002020202"⟩,
    ⟨1,[],digits "2021220121"⟩,
    ⟨1,[],digits "200212121212121"⟩,
    ⟨1,[],digits "2002020202122"⟩]

private theorem checkCross2 :
    valid (tag (recode 2)) (tag 2) joint pathCross2=true := by
  decide +kernel

private def pathCross3 : List Hop := [
    ⟨1,[],digits "200202001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨2,[(14,digits "22120121220122222021")],digits "200212121"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002020021"⟩,
    ⟨1,[],digits "200202001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "12202"⟩,
    ⟨1,[],digits "12221"⟩,
    ⟨0,[],digits "200212200020202"⟩]

private theorem checkCross3 :
    valid (tag (recode 3)) (tag 3) joint pathCross3=true := by
  decide +kernel

theorem passCross (i : Port) :
    Trio.Panel (tag i) (tag (recode i)) (tape joint) 204 (middle i) := by
  match i with
  | 0 => exact verify checkCross0
  | 1 => exact verify checkCross1
  | 2 => exact verify checkCross2
  | 3 => exact verify checkCross3

private def pathLast0 : List Hop := [
    ⟨1,[],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "121212020200121212020200122"), (14,digits "0122012212000122012212000122012212002")],digits "200212200"⟩,
    ⟨1,[],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private theorem checkLast0 :
    valid (register (signal 0)) (tag (recode 0)) terminal pathLast0=true := by
  decide +kernel

private def pathLast1 : List Hop := [
    ⟨1,[],digits "1220"⟩,
    ⟨3,[(14,digits "2212012121202"), (14,digits "121212020200121212122121"), (14,digits "012201221200012201221200012200121200")],digits "2001220122"⟩,
    ⟨1,[],digits "20012120"⟩,
    ⟨1,[],digits "20021221200"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩]

private theorem checkLast1 :
    valid (register (signal 1)) (tag (recode 1)) terminal pathLast1=true := by
  decide +kernel

private def pathLast2 : List Hop := [
    ⟨1,[],digits "202122"⟩,
    ⟨3,[(14,digits "2212012122012221"), (14,digits "121212020200121212020200122"), (14,digits "0122012212000122012212000122012212002")],digits "200212200"⟩,
    ⟨1,[],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private theorem checkLast2 :
    valid (register (signal 2)) (tag (recode 2)) terminal pathLast2=true := by
  decide +kernel

private def pathLast3 : List Hop := [
    ⟨1,[],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "121212020200121212020200122"), (14,digits "0122012212000122012212000122012212002")],digits "200212200"⟩,
    ⟨1,[],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private theorem checkLast3 :
    valid (register (signal 3)) (tag (recode 3)) terminal pathLast3=true := by
  decide +kernel

theorem passLast (i : Port) :
    Trio.Panel (tag (recode i)) (register (signal i)) (tape terminal) 166 9 := by
  match i with
  | 0 => exact verify checkLast0
  | 1 => exact verify checkLast1
  | 2 => exact verify checkLast2
  | 3 => exact verify checkLast3

def loop : Nat → Tape → Tape
  | 0, s => s
  | k+1, s => tape pair (loop k s)

theorem cycles (i : Port) (k : Nat) :
    Trio.Panel (tag i) (tag i) (loop k) (96*k) (speed i*k) := by
  induction k with
  | zero => exact Trio.Logic.idle _
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 96,Nat.add_comm _ (speed i)]
    exact (passFly i).follow ih

def layout (u v : Nat) (s : Tape) :=
  tape init (loop u (tape joint (loop v (tape terminal s))))

def width (u v : Nat) := 554+96*(u+v)
def base (u v : Nat) := 30+5*(u+v)

def extra (u v : Nat) : Port → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2+u+v
  | _ => 1+u

theorem panel (i : Port) (u v : Nat) :
    Trio.Panel (pattern (label i)) (register (signal i)) (layout u v)
      (width u v) (base u v + extra u v i) := by
  have p := (passIntro i).follow ((cycles i u).follow
    ((passCross i).follow ((cycles (recode i) v).follow (passLast i))))
  have e : start i+(speed i*u+(middle i+(speed (recode i)*v+9))) =
      base u v+extra u v i := by
    match i with
    | 0 => change 10+(5*u+(11+(5*v+9)))=30+5*(u+v)+0; omega
    | 1 => change 9+(5*u+(12+(5*v+9)))=30+5*(u+v)+0; omega
    | 2 => change 11+(6*u+(12+(6*v+9)))=30+5*(u+v)+(2+u+v); omega
    | 3 => change 11+(6*u+(11+(5*v+9)))=30+5*(u+v)+(1+u); omega
  rw [e,show 184+(96*u+(204+(96*v+166)))=width u v by unfold width; omega] at p
  exact p

def pack (u v : Nat) (s : Tape) := layout u v (reserve (base u v) s)

theorem run (u v : Nat) {x s : Tape} {n i : Nat} {j : Port}
    (hn : 2≤n) (h : Weight.State x n i (label j)) (d : drop x n=pack u v s) :
    Running (steps x (12*base u v)) (n+width u v) (i+extra u v j) (signal j) ∧
    drop (steps x (12*base u v)) (n+width u v)=s := by
  have p := panel j u v
  have q := Weight.cross p hn h d
  rw [show i+(base u v+extra u v j)=base u v+(i+extra u v j) by omega] at q
  refine ⟨⟨q.1.split.2,?_⟩,?_⟩
  · rw [←steps_add,←Nat.mul_add]
    exact q.2
  rw [Repeat.before,show trace _ _ _=stack (base u v) from (Distance.split q.1).1,
      p.after d,reserve,Repeat.packed]

theorem settings :
    width 35 137 = 17066 ∧ 12*base 35 137 = 10680 ∧
    List.map (extra 35 137) [0,1,2,3] = [0,0,174,36] := by decide +kernel

end Wave.Balance
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
