import Rule30.LampStopOctaveMeterSelect

/-!
The full signed integer is present at each command boundary, including
negative and zero values. A unit difference is 3060 ticks and 3060
absolute sites. The timing sign is available again after its operation,
and its physical state is the input to the next command.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open Wander (Cmd space time value code Live)
open Ruler (frame)

def track (A B X : Nat) (v : List Cmd) := arrival A B X+500+time true v
def site (j : Int) (A B X : Nat) (v : List Cmd) := j-↑(space v)-675+↑(track A B X v)
def epoch (A B X : Nat) (u : List Job) := track A B X (tasks u)
def position (j : Int) (A B X : Nat) (u : List Job) := site j A B X (tasks u)
def controller (u : List Job) := state true u
def rest (B n : Nat) (v : List Job) :=
  tasks v++(clear++(field (B+n)++close))

theorem coordinates (j : Int) {A B X : Nat} (u : List Job) (h : X≤B) :
    (↑(epoch A B X u):Int)+3060*register X u=↑A+500+3060*↑B+837142*↑u.length ∧
    position j A B X u+3060*register X u=j+↑A-175+3060*↑B-279701*↑u.length := by
  obtain ⟨a,b,_⟩ := cost true u
  unfold epoch position site track register arrival
  rw [a]
  omega

theorem distinct (A B : Nat) (u : List Job) {X Y : Nat} (h : X≤B) (l : Y≤B) :
    epoch A B X u=epoch A B Y u ↔ X=Y := by
  have a := (coordinates 0 (A:=A) u h).1
  have b := (coordinates 0 (A:=A) u l).1
  unfold register at a b
  omega

variable {x : Row} {A B X : Nat} {u v : List Job} {q r : List Cmd}

theorem split (B : Nat) (u v : List Job) :
    layout B (u++v)=tasks u++rest B (u++v).length v := by
  simp only [layout,fixed,tasks_add,rest,List.append_assoc]

theorem Ready.live (h : Ready x A B X u) (e : layout B u=q++r) :
    Live (run x (track A B X q)) (site (origin A u.length) A B X q-519) (value true q) r := by
  have g := h.cold
  rw [e] at g
  have a := Wander.enter g h.launch
  rw [show Tap.value .low=true by rfl,show Tally.mark .low=500 by rfl] at a
  have b := a.go (u:=q)
  rw [←Ruler.add] at b
  have f := b.physical
  rw [show origin A u.length-1194-↑(space q)+↑(arrival A B X+500+time true q:Nat)=
    site (origin A u.length) A B X q-519 by unfold site track;omega] at f
  exact f

theorem Ready.prefix (h : Ready x A B X (u++v)) :
    let j := origin A (u++v).length
    let t := epoch A B X u
    let i := position j A B X u
    run x t i=controller u ∧
    Live (run x t) (i-519) (controller u) (rest B (u++v).length v) := by
  have a := h.live (split B u v)
  rw [(cost true u).2.2] at a
  have b := a.1.raw
  rw [Int.sub_add_cancel] at b
  exact ⟨b,a⟩

theorem Ready.all (h : Ready x A B X u) (k : Nat) :
    let y := u.take k
    let j := origin A u.length
    let t := epoch A B X y
    let i := position j A B X y
    run x t i=controller y ∧
    (↑t:Int)+3060*register X y=↑A+500+3060*↑B+837142*↑y.length ∧
    i+3060*register X y=j+↑A-175+3060*↑B-279701*↑y.length := by
  have g : Ready x A B X (u.take k++u.drop k) := by simpa using h
  have f := (g.prefix (u:=u.take k) (v:=u.drop k)).1
  rw [List.take_append_drop] at f
  exact ⟨f,coordinates _ _ h.capacity⟩

theorem Ready.advance (a : Job) (h : Ready x A B X (u++a::v)) :
    let j := origin A (u++a::v).length
    let t := epoch A B X u
    let i := position j A B X u
    let b := a.act.apply (controller u)
    let r := run x (t+3742)
    r (i-1241)=b ∧
    Live r (i-1241-519) b (rail a.count++rest B (u++a::v).length v) ∧
    register X (u++[a])=register X u+a.amount (r (i-1241)) := by
  have y := h.prefix (u:=u) (v:=a::v)
  dsimp only [rest] at y
  simp only [tasks,task,List.cons_append,List.append_assoc] at y
  have g := y.2.next.physical
  rw [←run_add,show (Cmd.op a.act).ticks (controller u)=3742 by rfl,
    show (Cmd.op a.act).space=4983 by rfl,
    show ∀z:Int,z-519-↑(4983:Nat)+↑(3742:Nat)=z-1241-519 by intro;omega] at g
  have l := g.1.raw
  rw [Int.sub_add_cancel] at l
  refine ⟨l,g,?_⟩
  rw [l,update,(join true u [a]).1]
  rfl

end Rule30.LampStop.Octave.Meter
