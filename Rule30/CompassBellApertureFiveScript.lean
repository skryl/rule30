import Rule30.CompassBellApertureFiveCycle
import Rule30.WatchMotionLoop

/-!
Compile the three instructions of the five-state formula machine.
Every instruction moves 1536 sites in 4080 ticks, independent of
the instruction and of the register at entry.
-/
namespace Rule30.Watched.Control.Motion.Quint

inductive Step
  | p | q | r
  deriving DecidableEq, Repr

open Step

def body : Step → Program
  | p => packet .swap
  | q => loopFour
  | r => packet .rotate

def next : Step → State → State
  | p => act .swap
  | q => around
  | r => act .rotate

def shiftSize : Step → Nat
  | p => 312
  | q => 324
  | r => 288

def duration : Step → Nat
  | p => 828
  | q => 858
  | r => 768

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem sizes (a : Step) : width (body a)=shiftSize a ∧ time (body a)=duration a := by
  cases a <;> decide +kernel

def script (os : List Step) := os.flatMap body
def calcState (os : List Step) (i : State) := os.foldl (fun j a => next a j) i

theorem lengths (os : List Step) :
    width (script os)=(os.map shiftSize).sum ∧ time (script os)=(os.map duration).sum := by
  induction os with
  | nil => exact ⟨rfl,rfl⟩
  | cons a os ih =>
    obtain ⟨b,c,_⟩ := join (body a) (script os) (fun _ => false) 0
    rw [show script (a::os)=body a++script os by simp [script],b,c,ih.1,ih.2,
      (sizes a).1,(sizes a).2]
    simp [Nat.add_comm]

variable {x : Nat} {i : State}

theorem works (h : Holds x i) (os : List Step) :
    legal (script os) x=true ∧ Holds (result (script os) x) (calcState os i) := by
  induction os generalizing x i with
  | nil => exact ⟨rfl,h⟩
  | cons a os ih =>
    have u : legal (body a) x=true ∧ Holds (result (body a) x) (next a i) := by
      cases a
      · exact correct h .swap
      · exact cycled h
      · exact correct h .rotate
    obtain ⟨a₁,a₂⟩ := ih u.2
    obtain ⟨_,_,_,c,d⟩ := join (body a) (script os) (fun _ => false) x
    rw [show script (a::os)=body a++script os by simp [script],c,d,u.1,a₁]
    exact ⟨rfl,a₂⟩

def label (j : State) : State := [4,0,2,3,1][j.val]!
def symbol (j : State) := word (label j)
def Has (y : Nat) (j : State) := Holds y (label j)

def spell : Pulse.Five.Op → List Step
  | none => [q,r,r,p,q]
  | some false => [p,p,p,r,p]
  | some true => [q,q,r,r,p]

theorem table (a : Pulse.Five.Op) (i : State) :
    calcState (spell a) (label i)=label (Pulse.Five.act a i) := by
  have check : ∀ b : Bool, ∀ j : State,
      calcState (spell (some b)) (label j)=label (Pulse.Five.act (some b) j) := by decide +kernel
  cases a with
  | none => exact (show ∀ j : State,
      calcState (spell none) (label j)=label (Pulse.Five.act none j) by decide +kernel) _
  | some b => exact check b i

theorem block_size (a : Pulse.Five.Op) :
    width (script (spell a))=1536 ∧ time (script (spell a))=4080 := by
  rw [(lengths _).1,(lengths _).2]
  cases a with
  | none => decide
  | some b => cases b <;> decide

def text : List Pulse.Five.Op → Program
  | [] => []
  | a::as => text as ++ script (spell a)

theorem size (as : List Pulse.Five.Op) :
    width (text as)=1536*as.length ∧ time (text as)=4080*as.length := by
  induction as with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨b,c,_⟩ := join (text as) (script (spell a)) (fun _ => false) 0
    rw [text,b,c,ih.1,ih.2,(block_size a).1,(block_size a).2,List.length_cons]
    omega

theorem run_ok (h : Has x i) (as : List Pulse.Five.Op) :
    legal (text as) x=true ∧ Has (result (text as) x) (Pulse.Five.perm as i) := by
  induction as with
  | nil => exact ⟨rfl,h⟩
  | cons a as ih =>
    have f := works ih.2 (spell a)
    rw [table] at f
    obtain ⟨_,_,_,c,d⟩ := join (text as) (script (spell a)) (fun _ => false) x
    rw [text,c,d,ih.1,f.1]
    exact ⟨rfl,f.2⟩

theorem distinct (i j : State) : symbol i=symbol j ↔ i=j := by
  exact (show ∀ a b : State, symbol a=symbol b ↔ a=b by decide +kernel) i j

theorem initial_word (i : State) : Has (symbol i) i :=
  (show ∀ a : State, symbol a%2^112=symbol a by decide +kernel) i

def answerBit (i : State) := (symbol i).testBit 3

theorem Has.tag (h : Has x i) : Twelve.Tag x (answerBit i) := by
  have t : ∀ j : State, symbol j%2^13=Twelve.pattern (answerBit j) := by decide +kernel
  change x%2^112=symbol i at h
  rw [Twelve.Tag,←t,←h]
  omega

end Rule30.Watched.Control.Motion.Quint
