import Rule30.TrackFlagDuoCounter

/-! A clockless finite reader for the two-site walk. A previous pair,
three possible-stop bits and a saturated count give 4·8·6 states in
addition to startup. When the old pair is nonblank, its count is
the value from just before the pair, to allow a delayed report. -/
namespace Rule30.TrackFlag.Walk.Duo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Glide (Starts firstRule)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1800000

structure Memory where
  old : Sight
  one : Bool
  two : Bool
  three : Bool
  age : Counter

abbrev State := Option Memory

def transition (s : State) (u : Sight) : State × Bool :=
  match s with
  | none => (some ⟨u,false,false,false,0⟩,false)
  | some m =>
    let last := if m.old=blank then m.age else 0
    let save := if u=blank then rise last m.three else last
    let emit := decide (5≤m.age.val ∧ m.old=tip ∧ u=peak)
    (some ⟨u,stopped m.old u,m.one,m.two,save⟩,emit)

def state (f : Nat → Sight) : Nat → State
  | 0 => none
  | t+1 => (transition (state f t) (f t)).1

def hit (f : Nat → Sight) (t : Nat) := (transition (state f t) (f t)).2

def input (p : CTS.Program) (x : Row) (t : Nat) : Sight :=
  (run x t (address p t),run x t (address p t+1))

def saved (f : Nat → Sight) (t : Nat) :=
  if f t=blank then count f (t+1) else count f t

def model (f : Nat → Sight) : Nat → State
  | 0 => none
  | t+1 => some ⟨f t,tag f t,tag f (t-1),tag f (t-2),saved f t⟩

theorem last (f : Nat → Sight) (t : Nat) :
    (if f t=blank then saved f t else 0)=count f (t+1) := by
  by_cases h : f t=blank <;> simp [saved,count,h]

theorem next (f : Nat → Sight) (t : Nat) :
    (if f (t+1)=blank then rise (count f (t+1)) (tag f (t-2)) else count f (t+1))=
    saved f (t+1) := by
  rw [saved]
  split
  · rename_i h
    symm
    rw [count,if_pos h,key]
    rfl
  rfl

theorem emit (f : Nat → Sight) (t : Nat) :
    decide (5≤(saved f t).val ∧ f t=tip ∧ f (t+1)=peak)=pulse f (t+1) := by
  by_cases y : f t=blank
  · simp [pulse,y,blank,tip]
  rw [pulse,saved,if_neg y]

theorem rule (f : Nat → Sight) (t : Nat) :
    transition (model f t) (f t)=(model f (t+1),pulse f t) := by
  cases t with
  | zero => simp [transition,model,pulse,saved,count,tag,key,rise]
  | succ t =>
    simp only [model,transition,last,next,emit]
    rfl

theorem stored (f : Nat → Sight) (t : Nat) : state f t=model f t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state,ih,rule]

theorem reports (f : Nat → Sight) (t : Nat) : hit f t=pulse f t := by
  rw [hit,stored,rule]

theorem atTick {p : CTS.Program} (a : Starts p) (w : Word) (t : Nat) :
    hit (input p ((Queue.code p).row w)) (t+1)=true ↔
    ∃e,valid p e ∧ wins p w e ∧ t=finish p e := by
  have q : input p=view p := by funext x t;rw [input,addressCorrect];rfl
  rw [q,reports,pulseEq,iffReport a]

theorem tail {p : CTS.Program} (a : Starts p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ hit (input p ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←TrackPairRead.stopWord]
  constructor
  · rintro ⟨t,_,g⟩
    cases t with
    | zero => contradiction
    | succ t =>
      obtain ⟨e,_,m,_⟩ := (atTick a _ _).mp g
      exact ⟨plan p e,m⟩
  rintro ⟨h,f⟩
  change h=w++TrackPairRead.written p h at f
  have g := congrArg List.length f
  rw [List.length_append] at g
  obtain ⟨e,l,b,y⟩ := Walk.late p h cut (by omega)
  exact ⟨finish p e+1,by unfold finish;omega,
    (atTick a _ _).mpr ⟨e,b,by rwa [wins,y],rfl⟩⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ hit (input Fixed.source x) t=true) ↔ Two.CM.Terminates p s :=
  (tail (firstRule Fixed.P) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ hit (input Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s :=
  (tail (firstRule Twin.Fixed.P) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackFlag.Walk.Duo
