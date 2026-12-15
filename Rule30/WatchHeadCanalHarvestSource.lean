import Rule30.WatchHeadCanalWireResult

/-! A width parameter controls arbitrarily many unmarked
commands before a third-generation positive. All inputs
share the same five-phase cyclic shape at each width. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest
open Compass.Pulse (Word)

def zeros (m : Nat) := List.replicate (5*m+2) false
def cargo (m : Nat) := false::false::true::zeros m
def prog (m : Nat) (p : Bool) : CTS.Program := ⟨5,by decide,fun i => match i.val with
  | 0 => [p]
  | 2 => cargo m
  | _ => []⟩

def goal (m : Nat) (p : Bool) : Plan.Target := ⟨prog m p,⟨3,by change 3<5;decide⟩,5*m+5,by omega,by
  intro i
  change (match i.val with
    | 0 => [p]
    | 2 => cargo m
    | _ => ([] : Word)).length≤_
  split <;> simp [cargo,zeros] <;> omega⟩

def source (m : Nat) (p a b : Bool) := CTS.initial (prog m p) [a,b]
def current (m : Nat) (p a b : Bool) (i : Nat) :=
  iterateSource CTS.next (source m p a b) i
def marked (m : Nat) (p a b : Bool) := Halts CTS.next (goal m p).marked (source m p a b)
def count (m : Nat) := 8+5*m
def station (m i : Nat) : CTS.Config (prog m true) :=
  ⟨⟨3,by change 3<5;decide⟩,List.replicate (5*i) false++[true]⟩

def view {m : Nat} {p : Bool} (s : CTS.Config (prog m p)) :=
  s.tape.head?.isSome && !(s.phase.val==3 && s.tape.head?==some true)

theorem decode {m : Nat} {p : Bool} {s : CTS.Config (prog m p)} (h : view s=true) :
    ¬CTS.halted s ∧ ¬(goal m p).marked s := by
  constructor
  · intro g
    rw [view,show s.tape=[] from g] at h
    contradiction
  rintro ⟨g,u⟩
  have f : s.phase.val=3 := congrArg Fin.val g
  rw [view,f,u] at h
  contradiction

variable (m : Nat) (p a b : Bool)

theorem initial :
    (current m p a b 1).tape=b::(if a then [p] else []) ∧
    (current m p a b 2).tape=(if a then [p] else []) ∧
    (current m p a b 3).tape=(if p && a then cargo m else []) := by
  cases p <;> cases a <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem off (h : ¬(p=true ∧ a=true)) : ¬marked m p a b := by
  rintro ⟨i,g⟩
  have f : CTS.halted (current m p a b 3) := by
    rw [CTS.halted,(initial m p a b).2.2,if_neg (fun e => h ((Bool.and_eq_true ..).mp e))]
  by_cases q : i<3
  · have t := congrArg Fin.val g.1
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with r|r|r <;> rw [r] at t
    · exact absurd (show 0=3 from t) (by decide)
    · cases a <;> cases b <;> exact absurd (show 1=3 from t) (by decide)
    cases a <;> cases b <;> exact absurd (show 2=3 from t) (by decide)
  rw [show i=3+(i-3) by omega,Latch.Scan.add] at g
  exact Queue.silent (p:=goal m p) f _ g

def stage (m : Nat) : CTS.Config (prog m true) :=
  ⟨⟨3,by change 3<5;decide⟩,false::false::true::false::false::List.replicate (5*m) false⟩

theorem three : current m true true b 3=stage m := by cases b <;> rfl

theorem transfer (i : Nat) : current m true true b (3+i)=iterateSource CTS.next (stage m) i := by
  rw [current,Latch.Scan.add,←current,three]

theorem generations :
    (current m true true b 2).tape=[true] ∧
    (current m true true b 3).tape=cargo m ∧
    (current m true true b 5).tape=true::zeros m ∧
    (current m true true b 6).tape=zeros m++[true] ∧
    current m true true b 8=station m m := by
  refine ⟨(initial m true true b).2.1,(initial m true true b).2.2,?_⟩
  rw [show 5=3+2 by decide,show 6=3+3 by decide,show 8=3+5 by decide,
    transfer,transfer,transfer]
  simp [iterateSource,CTS.next,prog,stage,station]
  exact ⟨rfl,rfl,rfl⟩

theorem before (i : Nat) (h : i<8) :
    ¬CTS.halted (current m true true b i) ∧ ¬(goal m true).marked (current m true true b i) := by
  by_cases g : i<3
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with k|k|k <;> rw [k] <;> cases b <;> exact decode rfl
  let j := i-3
  rw [show i=3+j by unfold j;omega,transfer]
  apply decode
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by unfold j;omega) with k|k|k|k|k <;>
    rw [k] <;> simp [view,iterateSource,CTS.next,prog,stage] <;> decide

theorem lap (i : Nat) :
    iterateSource CTS.next (station m (i+1)) 5=station m i ∧
    ∀ j<5, view (iterateSource CTS.next (station m (i+1)) j)=true := by
  have f : station m (i+1)=
      (⟨⟨3,by change 3<5;decide⟩,false::false::false::false::false::(station m i).tape⟩ :
        CTS.Config (prog m true)) := by rw [station,Nat.mul_succ];rfl
  rw [f]
  constructor
  · simp [iterateSource,CTS.next,prog,station] <;> rfl
  intro j l
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with h|h|h|h|h <;> rw [h] <;> simp [view,iterateSource,CTS.next,prog] <;> decide

theorem atLap (i : Nat) (h : i≤m) : current m true true b (8+5*i)=station m (m-i) := by
  induction i with
  | zero => exact (generations m b).2.2.2.2
  | succ i ih =>
    rw [show 8+5*(i+1)=8+5*i+5 by omega,current,Latch.Scan.add,←current,ih (by omega),
      show m-i=m-(i+1)+1 by omega,(lap m _).1]

theorem prior (i : Nat) (h : i<count m) :
    ¬CTS.halted (current m true true b i) ∧ ¬(goal m true).marked (current m true true b i) := by
  by_cases l : i<8
  · exact before m b i l
  let j := (i-8)/5
  let r := i-(8+5*j)
  have w : j<m ∧ r<5 ∧ i=8+5*j+r := by unfold count at h;unfold r j;omega
  rw [w.2.2,current,Latch.Scan.add,←current,atLap _ _ j (by omega),show m-j=m-j-1+1 by omega]
  exact decode ((lap m _).2 _ w.2.1)

theorem event :
    (current m true true b (count m)).tape=[true] ∧
    (goal m true).marked (current m true true b (count m)) ∧
    CTS.halted (current m true true b (count m+1)) := by
  have e : current m true true b (count m+1)=CTS.next (current m true true b (count m)) := by
    rw [current,Latch.Scan.add];rfl
  rw [e,count,atLap _ _ m (by omega),
    Nat.sub_self]
  exact ⟨rfl,⟨rfl,rfl⟩,rfl⟩

theorem answer : marked m p a b ↔ p=true ∧ a=true := by
  constructor
  · intro z
    exact Classical.byContradiction (fun g => off m p a b g z)
  rintro ⟨rfl,rfl⟩
  exact ⟨count m,(event m b).2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest
