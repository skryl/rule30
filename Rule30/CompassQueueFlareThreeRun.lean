import Rule30.CompassQueueFlareThreeAlarm
import Rule30.CompassQueueFlareAnswer

/-! A length-only hold keeps the data commands and reporting
after the actual marked launch. The three taps feed the register
at tick 23. Each source move has its true positive raw duration. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Triplet
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state elapsed)
open ForwardLoom.Switch.Three (program target value)
open Prefix (alarm)

def wait (n : Nat) := 2^(6*(n+3))
def dataTick (n : Nat) := 23+312*wait n
def machine := code wait
def wire (u : Word) := ops (wait u.length) u
def stream := ForwardLoom.Switch.Three.reader wire

theorem sizeNext (s : Config program) : (next s).tape.length≤s.tape.length := by
  have l : (program.rules s.phase).length≤1 := by
    unfold program
    dsimp
    split
    · decide
    split <;> decide
  cases e : s.tape with
  | nil => simp [next,e]
  | cons b v => cases b <;> simp [next,e] <;> omega

theorem sizeAt (w : Word) (i : Nat) : (state program w i).tape.length≤w.length := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [Focus.Path.successor]
    exact Nat.le_trans (sizeNext _) ih

variable (a b c : Bool) (u : Word)

theorem delay (i : Nat) (e : i≤u.length+3) :
    64*elapsed program (a::b::c::u) i<dataTick u.length ∧
      dataTick u.length<deadline wait u.length := by
  have g := sizeAt (a::b::c::u) i
  have d : limit (3*i) (state program (a::b::c::u) i).tape≤6*(u.length+3) := by
    simp only [List.length_cons] at g
    unfold limit
    omega
  have h : elapsed program (a::b::c::u) i≤wait u.length :=
    Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Queue.range ..).2
      (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) d))
  unfold dataTick deadline
  omega

theorem installed : (stream a b c u).x=machine.row (a::b::c::u) :=
  ForwardLoom.Switch.Three.installed wire a b c u

theorem observer : Halts next target.marked (initial program (a::b::c::u)) ↔
    ∃ i,(stream a b c u).RawReport [1,1,0] 2 i 0 :=
  ForwardLoom.Switch.Three.observer wire a b c u

theorem moving (i : Nat) (h : Focus.Path.live program (a::b::c::u) (i+1)) :
    let q := stream a b c u
    let n := elapsed program (a::b::c::u) i
    let s := state program (a::b::c::u) i
    q.State s n ∧ q.parse (q.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ v,q.RawMove [1,1,0] (q.row n) v ↔ v=t) ∧
        n+t=elapsed program (a::b::c::u) (i+1) ∧ q.State (next s) (n+t) :=
  Focus.Path.move (c:=stream a b c u) (ForwardLoom.Switch.Three.loaded ..) rfl h

def Covers := Halts next target.marked (initial program (a::b::c::u)) → Hit a b c u

def answer (e : Covers a b c u) : Couple.Answer target where
  w := a::b::c::u
  clock := stream a b c u
  loaded := ForwardLoom.Switch.Three.loaded ..
  launched := rfl
  sound := by
    intro f
    rw [installed] at f
    obtain ⟨i,_,m⟩ := sound a b c u ((detector ..).mp f)
    exact (observer ..).mp ⟨i,m⟩
  answer := by
    intro f
    have g := e ((observer ..).mpr f)
    obtain ⟨i,l,m⟩ := sound a b c u g
    refine ⟨i,deadline wait u.length,?_,Nat.lt_trans (delay a b c u i l).1 (delay a b c u i l).2,?_⟩
    · have r := (stream a b c u).rawMarkedStep (p:=target)
        (ForwardLoom.Switch.Three.loaded ..)
        ((stream a b c u).start (show (stream a b c u).E=launch 0 (a::b::c::u) from rfl)) i
      exact r.mp m
    rw [installed]
    exact positive wait a b c u g

def simulation := Couple.Answer.simulation target

theorem initialized (e : Supported u) :
    simulation.Rel (initial program (a::b::c::u)) (machine.row (a::b::c::u)) := by
  rw [←installed]
  exact (answer a b c u (language a b c u e).mp).initRel

theorem correct (e : Supported u) :
    Halts next target.marked (initial program (a::b::c::u)) ↔
      alarm.eventually (machine.row (a::b::c::u)) :=
  simulation.correct (initialized a b c u e)

theorem launched (e : Covers a b c u) (i : Nat) (h : Couple.Path target (a::b::c::u) i) :
    let w := a::b::c::u
    let t := 64*elapsed program w i
    simulation.Rel (state program w i) (run (machine.row w) t) ∧
      ∀ j<t,¬alarm.fires (run (machine.row w) j) := by
  dsimp only
  rw [←installed]
  exact ⟨Couple.Answer.Rel.launch (answer a b c u e) i h,(answer a b c u e).clear h⟩

open ForwardLoom.Switch (build front coast)

theorem retained :
    let v := gate u::id::commands 3 u
    let i := ForwardLoom.Toggle.atSite (front (coast (wire u).length) (build v))
    let y := run (machine.row (a::b::c::u)) (dataTick u.length)
    y (i+4)=(!a && b && !c) ∧ y (i+2)=c := by
  have h := ForwardLoom.Switch.Three.observe a b c (hold (wait u.length))
    (gate u::id::commands 3 u) (enough (wait u.length) u)
  dsimp only at h
  rw [neutral,show (hold (wait u.length)).length=wait u.length from List.length_replicate] at h
  dsimp only
  rw [machine,code,ForwardLoom.Switch.Three.encoded,wire,ops,script,dataTick]
  have z : decide (value a b c=.first)=(!a && b && !c) ∧ decide (value a b c=.third)=c := by
    cases a <;> cases b <;> cases c <;> decide
  exact ⟨h.1.trans z.1,h.2.trans z.2⟩

theorem chronological (l : u.length%3=2) (e : ¬Seen 2 3 u) :
    let w := false::true::false::u
    let q := stream false true false u
    let i := u.length+3
    let n := elapsed program w i
    let t := 64*n
    let s := state program w i
    Couple.Path target w i ∧ target.marked s ∧
      q.State s n ∧ q.parse (q.row n) (3*i) s.tape=true ∧ q.Mark 3 2 (q.row n) ∧
      simulation.Rel s (run (machine.row w) t) ∧
      t<dataTick u.length ∧ dataTick u.length<deadline wait u.length ∧
      Flare.first (machine.row w) (deadline wait u.length) := by
  let w := false::true::false::u
  let q := stream false true false u
  let i := u.length+3
  obtain ⟨a,m,f⟩ := generated wait u l e
  have p : Couple.Path target w i := by
    intro j b
    refine ⟨?_,a j b⟩
    intro z
    have r : target.marked (iterateSource next (initial program w) i) := m
    rw [show i=j+(i-j) by omega,Focus.Path.plus] at r
    exact Queue.silent (p:=target) z _ r
  obtain ⟨g,y⟩ := Focus.Path.reaches p.live
  have h : q.E+elapsed program w i=launch (3*i) (state program w i).tape := y
  have r : q.State (state program w i) (elapsed program w i) := ⟨3*i,g,h⟩
  have x : Covers false true false u := fun _ => .inr (.inr ⟨l,rfl,rfl⟩)
  obtain ⟨d,t⟩ := delay false true false u i (Nat.le_refl _)
  exact ⟨p,m,r,(q.parsed h ..).mpr ⟨rfl,rfl⟩,(q.mark (p:=target) r).mp m,
    (launched _ _ _ _ x i p).1,d,t,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Triplet
