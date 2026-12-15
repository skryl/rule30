import Rule30.CompassQueueFlareCascadeAlarm
import Rule30.CompassQueueFlareAnswer
import Rule30.CompassQueueFlareGrowthBound

/-! A length-only hold keeps the data commands and reporting
after the actual marked launch. The three taps feed the register
at tick 22. Each source move has its true positive raw duration. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state elapsed)
open ForwardLoom.Switch.Cascade (program target value)
open Prefix (alarm)

def wait (n : Nat) := 2^(120*n+108)
def dataTick (n : Nat) := 22+312*wait n
def machine := code wait
def wire := ops wait
def stream := ForwardLoom.Switch.Cascade.reader wire

theorem sizeNext (s : Config program) : (next s).tape.length≤s.tape.length+2 := by
  have l : (program.rules s.phase).length≤3 := by
    unfold program
    dsimp
    split
    · decide
    split <;> decide
  cases e : s.tape with
  | nil => simp [next,e]
  | cons b v => cases b <;> simp [next,e] <;> omega

theorem sizeAt (w : Word) (i : Nat) : (state program w i).tape.length≤w.length+2*i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [Focus.Path.successor]
    have h := sizeNext (state program w i)
    omega

variable (w : Word)

theorem delay (i : Nat) (e : i≤13*w.length+12) :
    32*elapsed program w i<dataTick w.length ∧
      dataTick w.length<deadline wait w.length := by
  have g := sizeAt w i
  have d : limit (3*i) (state program w i).tape≤120*w.length+108 := by
    unfold limit
    omega
  have h : elapsed program w i≤wait w.length :=
    Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Queue.range ..).2
      (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) d))
  unfold dataTick deadline
  omega

theorem installed : (stream w).x=machine.row w :=
  ForwardLoom.Switch.Cascade.installed wire w

theorem observer : Halts next target.marked (initial program w) ↔
    ∃ i,(stream w).RawReport [3,1,0] 2 i 0 :=
  ForwardLoom.Switch.Cascade.observer wire w

theorem moving (i : Nat) (h : Focus.Path.live program w (i+1)) :
    let q := stream w
    let n := elapsed program w i
    let s := state program w i
    q.State s n ∧ q.parse (q.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ v,q.RawMove [3,1,0] (q.row n) v ↔ v=t) ∧
        n+t=elapsed program w (i+1) ∧ q.State (next s) (n+t) :=
  Focus.Path.move (c:=stream w) (ForwardLoom.Switch.Cascade.loaded ..) rfl h

def answer : Couple.Answer target where
  w := w
  clock := stream w
  loaded := ForwardLoom.Switch.Cascade.loaded ..
  launched := rfl
  sound := by
    intro f
    rw [installed] at f
    exact (observer w).mp ((detector wait w).mpr f)
  answer := by
    intro f
    have g := (observer w).mpr f
    obtain ⟨i,l,m⟩ := byBound 0 w ((language 0 w).mp g)
    refine ⟨i,deadline wait w.length,?_,Nat.lt_trans (delay w i l).1 (delay w i l).2,?_⟩
    · have r := (stream w).rawMarkedStep (p:=target)
        (ForwardLoom.Switch.Cascade.loaded ..)
        ((stream w).start (show (stream w).E=launch 0 w from rfl)) i
      exact r.mp m
    rw [installed]
    exact positive wait w g

def simulation := Couple.Answer.simulation target

theorem initialized :
    simulation.Rel (initial program w) (machine.row w) := by
  rw [←installed]
  exact (answer w).initRel

theorem correct :
    Halts next target.marked (initial program w) ↔
      alarm.eventually (machine.row w) :=
  simulation.correct (initialized w)

theorem launched (i : Nat) (h : Couple.Path target w i) :
    let t := 32*elapsed program w i
    simulation.Rel (state program w i) (run (machine.row w) t) ∧
      ∀ j<t,¬alarm.fires (run (machine.row w) j) := by
  dsimp only
  rw [←installed]
  exact ⟨Couple.Answer.Rel.launch (answer w) i h,(answer w).clear h⟩

open ForwardLoom.Switch (build front coast)

theorem retained :
    let a := w[0]?.getD false
    let b := w[1]?.getD false
    let c := w[2]?.getD false
    let v := tail w.length (w.drop 3)
    let i := ForwardLoom.Toggle.atSite
      (front (coast (wire w.length (w.drop 3)).length) (build v))
    let y := run (machine.row w) (dataTick w.length)
    y (i+4)=(!(a || b || c)) ∧ y (i+2)=(b || c) := by
  have h := ForwardLoom.Switch.Cascade.observe (w[0]?.getD false) (w[1]?.getD false)
    (w[2]?.getD false) (hold (wait w.length))
    (tail w.length (w.drop 3)) (enough wait w.length (w.drop 3))
  dsimp only at h
  rw [neutral,show (hold (wait w.length)).length=wait w.length from List.length_replicate] at h
  dsimp only
  rw [machine,code,ForwardLoom.Switch.Cascade.fromWord,wire,ops,script,dataTick]
  have z (a b c : Bool) : decide (value a b c=.first)=(!(a || b || c)) ∧
      decide (value a b c=.third)=(b || c) := by
    cases a <;> cases b <;> cases c <;> decide
  exact ⟨h.1.trans (z ..).1,h.2.trans (z ..).2⟩

theorem firstBy (h : Halts next target.marked (initial program w)) :
    ∃ i<13*w.length+13,target.marked (state program w i) ∧ Couple.Path target w i := by
  let f := fun i => target.marked (state program w i)
  letI : DecidablePred f := by intro i;unfold f Plan.Target.marked;infer_instance
  obtain ⟨j,l,m⟩ := byBound 0 w ((language 0 w).mp h)
  obtain ⟨i,a,g,t⟩ := Growth.Classify.minimal f (13*w.length+13) ⟨j,by omega,m⟩
  refine ⟨i,a,g,?_⟩
  intro k b
  refine ⟨?_,t k b⟩
  intro d
  change target.marked (iterateSource next (initial program w) i) at g
  rw [show i=k+(i-k) by omega,Focus.Path.plus] at g
  exact Queue.silent (p:=target) d _ g

theorem chronological (h : Halts next target.marked (initial program w)) :
    ∃ i<13*w.length+13,
      let q := stream w
      let n := elapsed program w i
      let t := 32*n
      let s := state program w i
      Couple.Path target w i ∧ target.marked s ∧
        q.State s n ∧ q.parse (q.row n) (3*i) s.tape=true ∧ q.Mark 3 2 (q.row n) ∧
        simulation.Rel s (run (machine.row w) t) ∧
        t<dataTick w.length ∧ dataTick w.length<deadline wait w.length ∧
        Flare.first (machine.row w) (deadline wait w.length) := by
  obtain ⟨i,l,m,p⟩ := firstBy w h
  let q := stream w
  obtain ⟨g,y⟩ := Focus.Path.reaches p.live
  have a : q.E+elapsed program w i=launch (3*i) (state program w i).tape := y
  have r : q.State (state program w i) (elapsed program w i) := ⟨3*i,g,a⟩
  obtain ⟨d,t⟩ := delay w i (by omega)
  exact ⟨i,l,p,m,r,(q.parsed a ..).mpr ⟨rfl,rfl⟩,(q.mark (p:=target) r).mp m,
    (launched w i p).1,d,t,positive wait w h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade
