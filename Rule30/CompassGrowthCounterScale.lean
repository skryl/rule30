import Rule30.CompassGrowthCounterWaveSeed

/-!
A growing two-counter machine with an aperiodic correction branch.
Transfer two X into three Y. A remaining single X gives one Y and
selects a corrective increment. Copy Y back to X and repeat.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Two (Config Instr)
open Stop (odd)

inductive PC where
  | evenX | first | oddX | second | third | correct | testY | putX | stop
  deriving DecidableEq, Repr

def program (cut : Bool) : PC → Instr PC
  | .evenX => .decX .first .testY
  | .first => .incY .oddX
  | .oddX => .decX .second (if cut then .stop else .correct)
  | .second => .incY .third
  | .third => .incY .evenX
  | .correct => .incY .testY
  | .testY => .decY .putX .evenX
  | .putX => .incX .testY
  | .stop => .halt

def initial (x y : Nat) : Config PC := ⟨.putX,x,y⟩

def length (m : Nat) := 2*m+m/2
def route (m : Nat) (b : Bool) := 3*m/2+b.toNat
def grow (m : Nat) := route m (odd m)

theorem rounded (m : Nat) : 2*grow m=3*m+m%2 := by
  by_cases h : m%2=1 <;> simp [grow,route,odd,h] <;> omega

theorem larger {m : Nat} (h : 0<m) : m<grow m := by
  have := rounded m
  omega

inductive Place where
  | out (m k : Nat)
  | back (m v : Nat)
  deriving DecidableEq, Repr

def Place.mass : Place → Nat
  | .out m _ | .back m _ => m

def Place.side : Place → Bool
  | .out .. => false
  | .back .. => true

def beginAt (x y : Nat) := Place.back (x+y+1) (2*y+1)
def entry (m : Nat) := Place.out m 0
def test (m : Nat) := Place.out m (length m)
def returnTo (n : Nat) (b : Bool) := Place.back n (2*n+b.toNat)

def Valid : Place → Prop
  | .out m k => 0<m ∧ k≤length m
  | .back m v => 0<m ∧ v≤2*m+1

def next : Place → Place
  | .out m k =>
    if k=length m then returnTo (grow m) (odd m)
    else .out m (k+1)
  | .back m v =>
    if v=0 then entry m else .back m (v-1)

def forward (m k : Nat) : Config PC :=
  let a := 2*(k/5)
  let b := 3*(k/5)
  if k%5=0 then ⟨.evenX,m-a,b⟩
  else if k%5=1 then ⟨.first,m-(a+1),b⟩
  else if k%5=2 then ⟨.oddX,m-(a+1),b+1⟩
  else if k%5=3 then ⟨.second,m-(a+2),b+1⟩
  else ⟨.third,m-(a+2),b+2⟩

def backward (m v : Nat) : Config PC :=
  if v=2*m+1 then ⟨.correct,0,m-1⟩
  else ⟨if v%2=1 then .putX else .testY,(2*m-v)/2,v/2⟩

def report : Place → Config PC
  | .out m k => forward m k
  | .back m v => backward m v

theorem installed (x y : Nat) :
    Valid (beginAt x y) ∧ report (beginAt x y)=initial x y := by
  simp [beginAt,Valid,report,backward,initial,show 2*y+1≠2*(x+y+1)+1 by omega]
  all_goals omega

theorem fresh {p : Place} (h : Valid p) : Valid (next p) := by
  cases p with
  | out m k =>
    have a := larger h.1
    rw [next]
    split
    · cases odd m <;> simp [returnTo,Valid] <;> omega
    exact ⟨h.1,by have := h.2;omega⟩
  | back m v =>
    rw [next]
    split
    · exact ⟨h.1,Nat.zero_le _⟩
    exact ⟨h.1,by have := h.2;omega⟩

theorem final (m : Nat) :
    forward m (length m)=⟨if odd m then .oddX else .evenX,0,3*m/2⟩ := by
  by_cases h : m%2=1
  · simp [length,forward,odd,h,show (2*m+m/2)%5=2 by omega];omega
  simp [length,forward,odd,h,show (2*m+m/2)%5=0 by omega];omega

theorem push {m k : Nat} (h : k<length m) (cut : Bool) :
    Two.step (program cut) (forward m k)=forward m (k+1) := by
  unfold length at h
  have trans (a : Nat) (l : a<m) : m-a=m-(a+1)+1 := by omega
  by_cases e : k%5=0
  · simp [forward,e,show (k+1)%5=1 by omega,Two.step,program,
      trans (2*(k/5)) (by omega),show (k+1)/5=k/5 by omega]
  by_cases f : k%5=1
  · simp [forward,e,f,show (k+1)%5=2 by omega,Two.step,program,show (k+1)/5=k/5 by omega]
  by_cases g : k%5=2
  · simp [forward,e,f,g,show (k+1)%5=3 by omega,Two.step,program,
      trans (2*(k/5)+1) (by omega),show (k+1)/5=k/5 by omega,Nat.add_assoc]
  by_cases i : k%5=3
  · simp [forward,e,f,g,i,show (k+1)%5=4 by omega,Two.step,program,show (k+1)/5=k/5 by omega]
  simp [forward,e,f,g,i,show (k+1)%5=0 by omega,Two.step,program,
    show (k+1)/5=k/5+1 by omega]
  omega

theorem pull {m v : Nat} (p : 0<m) (h : v≤2*m+1) (l : 0<v) (cut : Bool) :
    Two.step (program cut) (backward m v)=backward m (v-1) := by
  by_cases e : v=2*m+1
  · simp [e,backward,Two.step,program];omega
  have f : v-1≠2*m+1 := by omega
  by_cases g : v%2=1
  · simp [backward,e,f,g,show (v-1)%2≠1 by omega,Two.step,program];omega
  simp [backward,e,f,g,show (v-1)%2=1 by omega,
    show v/2=(v-1)/2+1 by omega,Two.step,program]
  omega

theorem instruction {p : Place} (h : Valid p) :
    Two.step (program false) (report p)=report (next p) := by
  cases p with
  | out m k =>
    by_cases e : k=length m
    · have a := rounded m
      rw [report,e,final,next,if_pos rfl]
      cases b : odd m <;> simp [Two.step,program,returnTo,report,backward,grow,route,b]
    rw [next,if_neg e]
    exact push (by have := h.2;omega) _
  | back m v =>
    by_cases e : v=0
    · simp [e,next,report,entry,backward,forward,Two.step,program]
    rw [next,if_neg e]
    exact pull h.1 h.2 (by omega) _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
