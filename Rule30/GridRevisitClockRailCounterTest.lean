import Rule30.GridRevisitClockRailCounter

/-!
A fixed stationary alarm on the unbounded Guard counter. The loader
depends only on instruction count, the threshold and literal commands.
No partial sum or test result is used to place the closing patch.
-/
namespace Rule30.Grid.Revisit.ClockRail.Machine
open Cap (Line Layout Pulse close)
set_option maxHeartbeats 3100000
set_option maxRecDepth 4800

def expand : List Cmd → List Cmd
  | [] => []
  | c::w => List.replicate 53 c ++ expand w

def threshold (z : Nat) := 53*z+19
def layers (m z : Nat) :=
  max (threshold z+36) ((15*threshold z+2*delay m+450)/218)
def offset (m z : Nat) := length m+218*layers m z-15*threshold z-delay m-1
def begin (m z : Nat) := delay m+15*threshold z+495*layers m z-232
def raw (w : List Cmd) (z : Nat) (b : Bool) :=
  close (board (offset w.length z) w b) 11 (begin w.length z)
def input (w : List Cmd) (z : Nat) (b : Bool) := raw (expand w) z b

theorem layout (m z : Nat) :
    Layout (offset m z) (length m) (delay m) 11 (begin m z) (layers m z) (threshold z) := by
  have k : threshold z+36≤layers m z := Nat.le_max_left _ _
  have a : (15*threshold z+2*delay m+450)/218≤layers m z := Nat.le_max_right _ _
  have d : 4≤delay m := by unfold delay;omega
  unfold begin offset
  refine ⟨by omega,by omega,by omega,k,?_⟩
  unfold delay ticks
  omega

variable {i j z : Nat} {c : Cmd} {w v : List Cmd} {b : Bool}

theorem value_append (i : Nat) (w v : List Cmd) :
    value i (w++v)=value (value i w) v := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih => rw [List.cons_append,value,value,ih]

theorem safe_append (i : Nat) (w v : List Cmd) :
    Safe i (w++v) ↔ Safe i w ∧ Safe (value i w) v := by
  induction w generalizing i with
  | nil => simp [Safe,value]
  | cons c w ih => rw [List.cons_append,Safe,Safe,value,ih,and_assoc]

def shift (c : Cmd) (i n : Nat) :=
  if c.1 && c.2 then i+n else if c.1 || c.2 then i else i-n

theorem copies (c : Cmd) (i n : Nat) (h : c.1=true ∨ c.2=true ∨ n≤i) :
    Safe i (List.replicate n c) ∧ value i (List.replicate n c)=shift c i n := by
  induction n with
  | zero => simp [Safe,value,shift]
  | succ n ih =>
    have z : c.1=true ∨ c.2=true ∨ n≤i := by
      rcases h with a|a|a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      exact Or.inr (Or.inr (by omega))
    obtain ⟨p,q⟩ := ih z
    rw [List.replicate_succ',safe_append,value_append,q]
    refine ⟨⟨p,?_⟩,?_⟩
    · rcases c with ⟨_|_,_|_⟩ <;> simp [Safe,legal,shift] at * <;> omega
    rcases c with ⟨_|_,_|_⟩ <;> simp [value,step,shift] at * <;> omega

theorem repetition (h : legal i c) :
    Safe (53*i) (List.replicate 53 c) ∧
      value (53*i) (List.replicate 53 c)=53*step i c := by
  have u : c.1=true ∨ c.2=true ∨ 53≤53*i := by
    rcases c with ⟨_|_,_|_⟩ <;> simp [legal] at * <;> omega
  obtain ⟨p,q⟩ := copies c (53*i) 53 u
  refine ⟨p,q.trans ?_⟩
  rcases c with ⟨_|_,_|_⟩ <;> simp [shift,step,legal] at * <;> omega

theorem expanded (h : Safe i w) :
    Safe (53*i) (expand w) ∧ value (53*i) (expand w)=53*value i w := by
  induction w generalizing i with
  | nil => exact ⟨trivial,rfl⟩
  | cons c w ih =>
    rw [Safe] at h
    obtain ⟨p,q⟩ := repetition h.1
    rw [expand,safe_append,value_append,q,value]
    exact ⟨⟨p,(ih h.2).1⟩,(ih h.2).2⟩

theorem size (w : List Cmd) : (expand w).length=53*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [expand,List.length_append,List.length_replicate,List.length_cons,ih]
    omega

theorem early (h : Safe 0 w) (l : value 0 w≤53*z) : Pulse (raw w z false) := by
  exact (layout w.length z).early (delivers _ _ h) (by unfold threshold;omega)

theorem late (h : Safe 0 w) (l : 53*(z+1)≤value 0 w ∨ b=true) : ¬Pulse (raw w z b) := by
  apply (layout w.length z).silent (delivers _ _ h)
  exact l.imp_left (by unfold threshold;omega)

theorem test (h : Safe 0 w) (z : Nat) (b : Bool) :
    Pulse (input w z b) ↔ b=false ∧ value 0 w≤z := by
  obtain ⟨p,q⟩ := expanded h
  have g := delivers (offset (expand w).length z) b p
  rw [q] at g
  exact (layout _ _).test g

theorem zero (h : Safe 0 w) :
    Pulse (input w 0 false) ↔ value 0 w=0 := by simp [test h]

theorem shared (w v : List Cmd) (a b : Bool) (l : w.length=v.length) (z : Nat)
    (i : Int) (u : i< -231-↑(begin (53*w.length) z)) :
    input w z a i=input v z b i := by
  rw [input,input,raw,raw,size,size,←l,close,if_pos u,close,if_pos u]

theorem west (w : List Cmd) (z : Nat) (b : Bool) :
    HiddenTile.Restart.Past (input w z b) (-927-4*↑(begin (53*w.length) z)) := by
  rw [input,raw,size]
  exact Cap.past _ _ _

theorem east (w : List Cmd) (z : Nat) (b : Bool)
    (i : Int) (l : ↑(offset (53*w.length) z)-2≤i) : input w z b i=false := by
  rw [input,raw,size,close,if_neg (by omega),board,if_neg (by omega)]

end Rule30.Grid.Revisit.ClockRail.Machine
