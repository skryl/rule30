import Rule30.CompassQueueFlareCascadeRun

/-! An unbounded family differs at just the second Queue tap.
The negative trajectory writes forever. On the positive trajectory,
two complete generations precede the first marked one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state plus elapsed)
open ForwardLoom.Switch.Cascade (program target)
open Prefix (alarm)

def blocks : Nat → Word
  | 0 => []
  | n+1 => true::false::false::blocks n

def cycle (n : Nat) := blocks (n+1)
def change (n : Nat) := true::true::false::blocks n
def middle (n : Nat) := true::false::false::true::blocks n
def finish (n : Nat) := blocks 2++List.replicate n true

def Route (s : Config program) (n : Nat) (z : Config program) :=
  iterateSource next s n=z ∧ ∀ i<n,¬target.marked (iterateSource next s i)

theorem Route.then {s z v : Config program} {n k : Nat}
    (a : Route s n z) (b : Route z k v) : Route s (n+k) v := by
  refine ⟨by rw [plus,a.1,b.1],?_⟩
  intro i l
  by_cases h : i<n
  · exact a.2 _ h
  rw [show i=n+(i-n) by omega,plus,a.1]
  exact b.2 _ (by omega)

theorem route (j : Nat) (w v : Word) (h : ¬Seen 2 j w) :
    Route (row j (w++v)) w.length (row (j+w.length) (v++packets j w)) :=
  ⟨iterate ..,earlier j w v h⟩

theorem allOf (j : Nat) (w : Word) (h : ¬Seen 2 j w) :
    Route (row j w) w.length (row (j+w.length) (packets j w)) := by
  simpa using route j w [] h

variable (n : Nat)

theorem length : (blocks n).length=3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [blocks,ih];omega

theorem outZero (j : Nat) (e : j%3=0) :
    packets j (blocks n)=blocks n ∧ ¬Seen 1 j (blocks n) ∧ ¬Seen 2 j (blocks n) := by
  induction n generalizing j with
  | zero => simp [blocks,packets,Seen]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (j+3) (by omega)
    simp [blocks,packets,picked,Seen,e,a,b,c]

theorem outOne (j : Nat) (e : j%3=1) :
    packets j (blocks n)=List.replicate n true ∧ ¬Seen 2 j (blocks n) := by
  induction n generalizing j with
  | zero => simp [blocks,packets,Seen]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (j+3) (by omega)
    simp [blocks,packets,picked,Seen,e,a,b,List.replicate_succ]

theorem firstPass :
    Route (initial program (change n)) (3*n+3) (row 0 (middle n)) := by
  obtain ⟨a,_,g⟩ := outZero n 3 rfl
  have d : ¬Seen 2 0 (change n) := by simp [change,Seen,g]
  have v := allOf 0 (change n) d
  have m : (change n).length=3*n+3 := by simp [change,length]
  have o : packets 0 (change n)=middle n := by simp [change,packets,picked,a,middle]
  rw [m,o,modRow (i:=0+(3*n+3)) (j:=0) _ (by omega)] at v
  exact v

theorem secondPass :
    Route (row 0 (middle n)) (3*n+4) (row 1 (finish n)) := by
  obtain ⟨a,g⟩ := outOne n 4 rfl
  have d : ¬Seen 2 0 (middle n) := by simp [middle,Seen,g]
  have v := allOf 0 (middle n) d
  have m : (middle n).length=3*n+4 := by simp [middle,length]
  have o : packets 0 (middle n)=finish n := by simp [middle,packets,picked,a,finish,blocks]
  rw [m,o,modRow (i:=0+(3*n+4)) (j:=1) _ (by omega)] at v
  exact v

theorem finishPass : ∃ z, Route (row 1 (finish (n+2))) 7 z ∧ target.marked z := by
  let p : Word := [true,false,false,true,false,false,true]
  have g : ¬Seen 2 1 p := by simp [Seen,p]
  have a := route 1 p (true::List.replicate n true) g
  have h : p++true::List.replicate n true=finish (n+2) := by
    simp [finish,p,blocks,List.replicate_succ]
  rw [h] at a
  exact ⟨_,a,(first ..).mpr ⟨by unfold p;decide,rfl⟩⟩

def markedStep (n : Nat) := 6*n+14

theorem generated :
    let w := change (n+2)
    let i := markedStep (n+2)
    Couple.Path target w i ∧ target.marked (state program w i) := by
  obtain ⟨z,g,m⟩ := finishPass n
  have a := ((firstPass (n+2)).then (secondPass (n+2))).then g
  rw [show 3*(n+2)+3+(3*(n+2)+4)+7=markedStep (n+2) by unfold markedStep;omega] at a
  have b : target.marked (state program (change (n+2)) (markedStep (n+2))) := by
    rw [state,a.1];exact m
  refine ⟨?_,b⟩
  intro j l
  refine ⟨?_,a.2 j l⟩
  intro e
  rw [state,show markedStep (n+2)=j+(markedStep (n+2)-j) by omega,plus] at b
  exact Queue.silent (p:=target) e _ b

theorem rotate : blocks n++[true,false,false]=blocks (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::false::false::(blocks n++[true,false,false])=
      true::false::false::blocks (n+1)
    rw [ih]

theorem cycleStep :
    iterateSource next (initial program (cycle n)) 3=initial program (cycle n) := by
  change iterateSource next (row 0 (true::false::false::blocks n)) 3=row 0 (blocks (n+1))
  simp only [iterateSource,nextRow,List.cons_append]
  simp [picked,rotate]
  exact modRow _ rfl

theorem forever (i : Nat) :
    let s := state program (cycle n) (3*i)
    s=initial program (cycle n) ∧ s.tape.head?=some true ∧
      program.rules s.phase=[true,false,false] := by
  suffices h : state program (cycle n) (3*i)=initial program (cycle n) from
    ⟨h,by rw [h];rfl,by rw [h];rfl⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state,Nat.mul_succ,plus,show iterateSource next _ _=_ from ih,cycleStep]

theorem unmarked : ¬Halts next target.marked (initial program (cycle n)) := by
  obtain ⟨_,a,b⟩ := outZero (n+1) 0 rfl
  exact stable 0 _ ⟨by unfold End cycle;rw [length];omega,a,b⟩

def cell (k : Nat → Nat) (n : Nat) :=
  ForwardLoom.Switch.Cascade.cut (ops k ((blocks n).length+3) (blocks n))+5

theorem trigger (k : Nat → Nat) :
    let m := n+2
    let x := (code k).row (cycle m)
    let y := (code k).row (change m)
    Copy.flip x (cell k m)=y ∧
      (∀ t,¬alarm.fires (run x t)) ∧
      Flare.first y (deadline k (change m).length) := by
  exact ⟨ForwardLoom.Switch.Cascade.changeSecond (ops k) true false (blocks (n+2)),
    silent k _ (unmarked _),positive k _ ⟨markedStep (n+2),(generated n).2⟩⟩

theorem paired :
    let m := n+2
    let i := markedStep m
    let w := change m
    let q := stream w
    let t := elapsed program w i
    let s := state program w i
    q.tap 4=cell wait m ∧
    q.State s t ∧ q.parse (q.row t) (3*i) s.tape=true ∧ q.Mark 3 2 (q.row t) ∧
      simulation.Rel s (run (machine.row w) (32*t)) ∧
      32*t<dataTick w.length ∧ dataTick w.length<deadline wait w.length ∧
      Flare.first (machine.row w) (deadline wait w.length) := by
  let m := n+2
  let i := markedStep m
  let w := change m
  let q := stream w
  obtain ⟨p,y⟩ := generated n
  obtain ⟨g,a⟩ := Focus.Path.reaches p.live
  have e : q.E+elapsed program w i=launch (3*i) (state program w i).tape := a
  have r : q.State (state program w i) (elapsed program w i) := ⟨3*i,g,e⟩
  have l : i≤13*w.length+12 := by simp [w,change,length,i,markedStep];omega
  obtain ⟨d,f⟩ := delay w i l
  have b := ForwardLoom.Switch.Cascade.taps (wire w.length (blocks m)) true true false (launch 0 w)
  exact ⟨b.2.1,r,(q.parsed e ..).mpr ⟨rfl,rfl⟩,(q.mark (p:=target) r).mp y,
    (launched w i p).1,d,f,positive wait w ⟨i,y⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade
