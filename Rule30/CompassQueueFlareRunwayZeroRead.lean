import Rule30.CompassQueueFlareRunwayZeroTime

/-! The same physical moving rays supply a single clock for the
entire prefix. At the boundary both calibrations parse the same
payload at the same phase, with different addresses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
open Pulse (Word)
open Programs (layout Task)
open Fast (Clock)

def selected (b : Bool) : Plan.Target := if b then Live.target else target

def pack : (b : Bool) → CTS.Config (selected b).prog → Task
  | false,c => .inl c
  | true,c => .inr c

def input (s : Tape) (m : Nat) := prepend (2*m) (tape s)
def start (b : Bool) (s : Tape) (m : Nat) := board b s (ticks (2*m))
def atStep (b : Bool) (s : Tape) (m i : Nat) :=
  Focus.cfg (selected b).prog (3*i) (prepend (2*m-i) (tape s))
def source (b : Bool) (s : Tape) (m i : Nat) := pack b (atStep b s m i)
def early (b : Bool) (s : Tape) (m : Nat) :=
  prefixClock b s (ticks (2*m)) (launch 0 (input s m))

variable (b : Bool) (s : Tape) (m : Nat)

theorem first : source b s m 0=Programs.initial b (input s m) := by cases b <;> rfl

theorem last : source b s m (2*m)=Programs.initial b (tape s) := by
  have e : Queue.phase (selected b).prog (3*(2*m))=⟨0,(selected b).prog.positive⟩ := by
    apply Fin.ext
    change 3*(2*m)/3%(selected b).prog.size=0
    rw [show (selected b).prog.size=2 by cases b <;> rfl]
    omega
  rw [source,atStep,Focus.cfg,e,Nat.sub_self,none]
  cases b <;> rfl

theorem head {i : Nat} (l : i<2*m) :
    atStep b s m i=Focus.cfg (selected b).prog (3*i)
      (false::prepend (2*m-(i+1)) (tape s)) := by
  rw [atStep,show 2*m-i=2*m-(i+1)+1 by omega,plusOne]

theorem moves {i : Nat} (l : i<2*m) :
    Programs.nextTask (source b s m i)=source b s m (i+1) ∧
    ¬Programs.marked (source b s m i) := by
  have e : CTS.next (atStep b s m i)=atStep b s m (i+1) := by
    rw [head _ _ _ l,Focus.step,atStep,show 3*(i+1)=3*i+3 by omega]
    simp [production]
  constructor
  · cases b <;> exact congrArg (pack _) e
  rw [source,head _ _ _ l]
  cases b <;> simp [Programs.marked,pack,Plan.Target.marked,Focus.cfg]

theorem states {i : Nat} (l : i≤2*m) :
    iterateSource CTS.next (CTS.initial (selected b).prog (input s m)) i=atStep b s m i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Focus.Path.plus _ i 1,ih (by omega)]
    change CTS.next _=_
    rw [head _ _ _ l,Focus.step,atStep,show 3*(i+1)=3*i+3 by omega]
    simp [production]

theorem hostLoaded : (host b s).Loaded (selected b).prog := by
  rw [host,Programs.arranged]
  cases b
  · exact loaded s
  exact Live.loaded s

theorem loaded : (early b s m).Loaded (selected b).prog := by
  change (prefixClock b s (ticks (2*m)) _).table _ (board b s (ticks (2*m)))=_
  rw [table,←(geometry b s).1]
  exact hostLoaded b s

theorem parsed {i : Nat} (l : i≤2*m) :
    (early b s m).parse ((early b s m).row (pace i)) (3*i) (atStep b s m i).tape=true := by
  have h : (early b s m).E+pace i=launch (3*i) (atStep b s m i).tape :=
    status l (tape s)
  exact ((early b s m).parsed h ..).mpr ⟨rfl,rfl⟩

theorem commands {i : Nat} (l : i<2*m) :
    let q := early b s m
    q.parse (q.row (pace i)) (3*i) (false::prepend (2*m-(i+1)) (tape s))=true ∧
    ¬q.Mark 2 1 (q.row (pace i)) ∧
    (∀ t,q.RawMove (Fast.shape (selected b).prog) (q.row (pace i)) t ↔ t=3*8^i) ∧
    ticks (i+1)=ticks i+q.P*(3*8^i) := by
  have e : (early b s m).E+pace i=launch (3*i)
      (false::prepend (2*m-(i+1)) (tape s)) := by
    have h := status (Nat.le_of_lt l) (tape s)
    rw [show 2*m-i=2*m-(i+1)+1 by omega,plusOne] at h
    exact h
  dsimp only
  refine ⟨((early b s m).parsed e ..).mpr ⟨rfl,rfl⟩,?_,?_,?_⟩
  · rintro ⟨j,w,_,f⟩
    have u := (((early b s m).parsed e ..).mp f).2
    simp at u
  · intro t
    rw [(early b s m).rawMove (loaded b s m) e,cost,duration]
    simp [body,production]
  rw [ticks,pace,Nat.mul_add]
  rfl

theorem bridge :
    let q := early b s m
    let r := host b s
    let t := ticks (2*m)
    q.P=r.P ∧ q.d+↑t=r.d ∧
    (∀ j,q.tap j+↑t=r.tap j) ∧
    (∀ i,q.row (pace (2*m)) i=r.x (i+↑t)) ∧
    q.E+pace (2*m)=64^m*r.E ∧
    q.parse (q.row (pace (2*m))) (3*(2*m)) (tape s)=true ∧
    r.parse r.x 0 (tape s)=true := by
  obtain ⟨x,p,d,e⟩ := geometry b s
  dsimp only
  refine ⟨p.symm,?_,fun j => sameTap b s (ticks (2*m)) _ j,?_,?_,?_,?_⟩
  · rw [d]
    exact Int.sub_add_cancel ..
  · intro i
    change run (board b s (ticks (2*m))) (ticks (2*m)) (i+↑(ticks (2*m)))=_
    rw [restored,x]
  · rw [e]
    exact rebase m (tape s)
  · have a := parsed b s m (Nat.le_refl _)
    rw [atStep,Nat.sub_self,none] at a
    exact a
  have h : (host b s).E+0=launch 0 (tape s) := e
  have a := ((host b s).parsed h 0 (tape s)).mpr ⟨rfl,rfl⟩
  rwa [(host b s).zero] at a

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
