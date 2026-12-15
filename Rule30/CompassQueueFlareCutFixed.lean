import Rule30.CompassQueueFlareCutDouble

/-! With double spacing, the same site 10 is low on every
successful trial and high on every miss. Its edit is a permanent
veto on a mark and a forced first report on a miss. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
open Bell.Crest.Scan.Relay
open Pulse (Word)
open Flare.Relay (atStep target Active program oneMore)

private def pullback (e : Encoding) (f : Word → Word) : Encoding where
  left := e.left
  right := e.right
  start w := e.start (f w)
  data w := e.data (f w)

private theorem row (e : Encoding) (f : Word → Word) (w : Word) :
    (pullback e f).row w=e.row (f w) := rfl

private theorem patch (e : Encoding) (f : Word → Word) (w : Word) :
    (pullback e f).data w=e.data (f w) := rfl

def install := pullback Bell.Crest.Scan.Relay.code stretch

theorem dataEq (w : Word) :
    install.data w=Bell.Crest.Scan.Relay.code.data (stretch w) := patch _ _ _

def index (j : Nat) := 6*(j/3)+j%3
def time (j : Nat) := Bell.Crest.Scan.Relay.stamp (index j)
def testAt (k : Nat) := 24+572*k
def deadline (k : Nat) := 40+572*k

theorem identity (w : Word) : install.row w=Bell.Crest.Scan.Relay.code.row (stretch w) := row _ _ _
theorem empty : ¬alarm.eventually (install.row []) := by
  rw [identity];exact Bell.Crest.Scan.Relay.empty

theorem alignment (k : Nat) : index (3*k+1)=3*(2*k)+1 := by unfold index;omega
theorem increasing {i j : Nat} (l : i<j) : index i<index j := by unfold index;omega
theorem duration (j : Nat) :
    time j+22≤time (j+1) ∧ time (j+1)≤time j+528 := by unfold time Bell.Crest.Scan.Relay.stamp index;omega
theorem trialTime (k : Nat) : time (3*k+1)+2=testAt k := by
  unfold time Bell.Crest.Scan.Relay.stamp index testAt;omega

variable {w : Word} {j k : Nat}

theorem prior (f : Form w) (h : Before w j) : Before (stretch w) (index j) := by
  rcases paired f with a|⟨i,p,q⟩
  · exact fun s _ => (a s).2.2
  intro s l
  apply (q.1 s _).2
  have v := earlier h p
  have e := alignment i
  unfold index at *
  omega

theorem marked (f : Form w) (h : Before w (3*k+1)) :
    target.marked (atStep (stretch w) (3*(2*k)+1)) ↔
      target.marked (atStep w (3*k+1)) := by
  rcases paired f with a|⟨i,p,q⟩
  · exact iff_of_false (a _).2.2 (a _).1.2
  have e := earlier h p
  by_cases z : k=i
  · subst k
    exact iff_of_true q.2 p.2
  exact iff_of_false (q.1 _ (by omega)).2 (p.1 _ (by omega)).2

theorem fixed (f : Form w) (h : Before w (3*k+1)) :
    Trial (run (install.row w) (time (3*k+1))) false w k := by
  have v := prior f h
  rw [alignment] at v
  have a := Bell.Crest.Scan.Relay.checked (form f) v
  have r := a.2.2.trans (marked f h)
  rw [identity,time,alignment,strobe]
  refine trial a.2.1 ?_ r ?_
  · have q := (Bell.Crest.Scan.Relay.checked f h).2.2
    have g : ∀ a b : Bool,(a=false ↔ b=false) → a=b := by decide
    rw [Bell.Crest.Scan.Relay.head f h,scene,strobe,g _ _ (q.trans r.symm)]
  intro m
  have z := positive (form f) v ((marked f h).mpr m)
  rw [decide_eq_false (show (2*k)%2≠1 by omega)] at z
  exact z

theorem clear (f : Form w) (h : Before w j) (t : Nat) (l : t<time j) :
    ¬alarm.fires (run (install.row w) t) :=
  by rw [identity];exact clearUntil (form f) (prior f h) _ l

def simulation : Simulation (@CTS.next program) target.marked alarm where
  Rel s x := ∃ w j, Form w ∧ Before w j ∧ s=atStep w j ∧ x=run (install.row w) (time j)
  finish := by
    rintro _ _ ⟨w,j,f,h,rfl,rfl⟩ m
    have d : j%3=1 := by
      rw [←Bell.Crest.Scan.Relay.phaseAt f h];exact congrArg Fin.val m.1
    obtain ⟨k,rfl⟩ : ∃ k,j=3*k+1 := ⟨j/3,by omega⟩
    refine ⟨2+16,?_⟩
    rw [literal,run_add]
    exact (((fixed f h).correct).mpr m).1
  advance := by
    rintro _ _ ⟨w,j,f,h,rfl,rfl⟩ m
    have d := (duration j).1
    refine ⟨time (j+1)-time j,by omega,⟨w,j+1,f,h.next m,?_,?_⟩,?_⟩
    · rw [atStep,atStep,oneMore]
    · rw [←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [←run_add]
    exact clear f (h.next m) _ (by omega)

theorem initial (f : Form w) : simulation.Rel (CTS.initial program w) (install.row w) :=
  ⟨w,0,f,fun _ l => by omega,rfl,rfl⟩

theorem intrinsic (f : Form w) :
    alarm.eventually (install.row w) ↔ Halts CTS.next target.marked (CTS.initial program w) :=
  (simulation.correct (initial f)).symm

theorem functional {s r : CTS.Config program} {x : Row}
    (a : simulation.Rel s x) (b : simulation.Rel r x) : s=r := by
  obtain ⟨w,t,e,h,rfl,u⟩ := a
  obtain ⟨v,i,f,g,rfl,p⟩ := b
  rw [identity] at u p
  obtain ⟨q,z⟩ := uniqueCommand (form e) (prior e h) (form f) (prior f g) (u.symm.trans p)
  have l := injective e f q
  have m : t=i := by unfold index at z;omega
  rw [l,m]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
