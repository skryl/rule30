import Rule30.CompassQueueFlareLateAlarm
import Rule30.CompassQueueFlareGrowthBound

/-! A length-dependent hold places suffix processing and the
final report after the first marked launch on every positive input.
No hold is needed for the empty tape or a single symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state elapsed)
open Prefix (alarm)

def wait (n : Nat) := if n≤1 then 0 else 2^(6*n+3)
def dataTick (n : Nat) := 483+312*wait n
def machine := code wait
def wire := ops wait
def stream := reader wire

theorem sizeNext (s : Config program) : (next s).tape.length≤s.tape.length := by
  have l : (program.rules s.phase).length≤1 := by
    unfold program
    dsimp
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

variable (w : Word)

theorem estimate (i : Nat) (e : i≤bound w.length) :
    2*elapsed program w i<dataTick w.length ∧
      dataTick w.length<deadline wait w.length := by
  have g := sizeAt w i
  unfold bound at e
  have d : limit (3*i) (state program w i).tape≤3*i+3*w.length := by
    unfold limit
    omega
  have h : elapsed program w i≤2^(3*i+3*w.length) :=
    Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Queue.range ..).2
      (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) d))
  unfold dataTick deadline wait
  split
  · have a := Nat.le_trans h (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
      (by omega : 3*i+3*w.length≤6))
    omega
  have a := Nat.le_trans h (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (by omega : 3*i+3*w.length≤6*w.length+3))
  omega

theorem installed : (stream w).x=machine.row w :=
  placed wire w

theorem observer : Halts next target.marked (initial program w) ↔
    ∃ i,(stream w).RawReport [1,0] 1 i 0 :=
  rawObserver wire w

theorem moving (i : Nat) (h : Focus.Path.live program w (i+1)) :
    let q := stream w
    let n := elapsed program w i
    let s := state program w i
    q.State s n ∧ q.parse (q.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ v,q.RawMove [1,0] (q.row n) v ↔ v=t) ∧
        n+t=elapsed program w (i+1) ∧ q.State (next s) (n+t) :=
  Focus.Path.move (c:=stream w) (Late.loaded ..) rfl h

def answer : Couple.Answer target where
  w := w
  clock := stream w
  loaded := Late.loaded ..
  launched := rfl
  sound := by
    intro f
    rw [installed] at f
    exact (observer w).mp ((detector wait w).mpr f)
  answer := by
    intro f
    have g := (observer w).mpr f
    obtain ⟨i,l,m⟩ := byBound w ((language w).mp g)
    refine ⟨i,deadline wait w.length,?_,Nat.lt_trans (estimate w i l).1 (estimate w i l).2,?_⟩
    · have r := (stream w).rawMarkedStep (p:=target)
        (Late.loaded ..)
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
    let t := 2*elapsed program w i
    simulation.Rel (state program w i) (run (machine.row w) t) ∧
      ∀ j<t,¬alarm.fires (run (machine.row w) j) := by
  dsimp only
  rw [←installed]
  exact ⟨Couple.Answer.Rel.launch (answer w) i h,(answer w).clear h⟩

theorem firstBy (h : Halts next target.marked (initial program w)) :
    ∃ i<bound w.length+1,target.marked (state program w i) ∧ Couple.Path target w i := by
  let f := fun i => target.marked (state program w i)
  letI : DecidablePred f := by intro i;unfold f Plan.Target.marked;infer_instance
  obtain ⟨j,l,m⟩ := byBound w ((language w).mp h)
  obtain ⟨i,a,g,t⟩ := Growth.Classify.minimal f (bound w.length+1) ⟨j,by omega,m⟩
  refine ⟨i,a,g,?_⟩
  intro k b
  refine ⟨?_,t k b⟩
  intro d
  change target.marked (iterateSource next (initial program w) i) at g
  rw [show i=k+(i-k) by omega,Focus.Path.plus] at g
  exact Queue.silent (p:=target) d _ g

theorem chronological (h : Halts next target.marked (initial program w)) :
    ∃ i<bound w.length+1,
      let q := stream w
      let n := elapsed program w i
      let t := 2*n
      let s := state program w i
      Couple.Path target w i ∧ target.marked s ∧
        q.State s n ∧ q.parse (q.row n) (3*i) s.tape=true ∧ q.Mark 2 1 (q.row n) ∧
        simulation.Rel s (run (machine.row w) t) ∧
        t<dataTick w.length ∧ dataTick w.length<deadline wait w.length ∧
        Flare.first (machine.row w) (deadline wait w.length) := by
  obtain ⟨i,l,m,p⟩ := firstBy w h
  let q := stream w
  obtain ⟨g,y⟩ := Focus.Path.reaches p.live
  have a : q.E+elapsed program w i=launch (3*i) (state program w i).tape := y
  have r : q.State (state program w i) (elapsed program w i) := ⟨3*i,g,a⟩
  obtain ⟨d,t⟩ := estimate w i (by omega)
  exact ⟨i,l,p,m,r,(q.parsed a ..).mpr ⟨rfl,rfl⟩,(q.mark (p:=target) r).mp m,
    (launched w i p).1,d,t,positive wait w h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
