import Rule30.WatchHeadCanalOscillatorResult

/-! Two genuine launch times with the same positive payload. A neutral
leading command accounts for a four-tick difference. Every input executes
an arbitrary number of writes before the first generated candidate. The
negative case then returns to exactly the same live state every four pops. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open CTS (initial next halted)

def block : List Bool := [false,true,false,true]
def program : CTS.Program where
  size := 4
  positive := by decide
  rules j := if j.val=1 then [true] else if j.val=2 then block else []

def target : Plan.Target where
  prog := program
  mark := ⟨3,by decide⟩
  width := 4
  expands := by decide
  fits := by
    intro i
    change (if i.val=1 then [true] else if i.val=2 then block else []).length≤4
    unfold block
    split <;> repeat' first | split | decide

abbrev Tape := List Bool
abbrev Config := CTS.Config program
def atSlot (i : Nat) (w : Tape) : Config := ⟨⟨i%4,Nat.mod_lt _ (by decide)⟩,w⟩

def active : Nat → Tape
  | 0 => [true]
  | n+1 => true::false::false::false::active n
def copies : Nat → Tape
  | 0 => []
  | n+1 => block++copies n
def raw (n : Nat) (a b : Bool) := a::b::active n
def payload (n : Nat) (b : Bool) := (if b then [true] else [])++copies (n+1)
def index (n : Nat) := 4*n+3
def address (n : Nat) := 3*index n

def Walk (x : Config) (k : Nat) (y : Config) :=
  iterateSource next x k=y ∧ ∀j<k,¬halted (iterateSource next x j) ∧
    ¬target.marked (iterateSource next x j)

private theorem one {x y : Config} {k : Nat} (l : ¬halted x) (e : ¬target.marked x)
    (g : Walk (next x) k y) : Walk x (k+1) y := by
  refine ⟨g.1,?_⟩
  intro j h
  cases j with
  | zero => exact ⟨l,e⟩
  | succ j => exact g.2 j (by omega)

private theorem rest (x : Config) : Walk x 0 x := ⟨rfl,fun i l => by omega⟩

variable (n : Nat) (a b : Bool)

theorem length : (raw n a b).length=index n := by
  have h : (active n).length=4*n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [active,List.length_cons,ih];omega
  simp only [raw,List.length_cons,h,index]

theorem size : (copies n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,ih,show block.length=4 from rfl];omega

theorem shift : copies n++block=copies (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.append_assoc,ih];rfl

private theorem step0 {k : Nat} {w : Tape} {x : Bool} {y : Config}
    (h : Walk (atSlot 1 w) k y) : Walk (atSlot 0 (x::w)) (k+1) y := by
  apply one (by intro h;cases h) (by rintro ⟨h,_⟩;cases h)
  cases x
  · exact h
  change Walk (atSlot 1 (w++[])) k y
  rw [List.append_nil];exact h

private theorem step1 {k : Nat} {w : Tape} {x : Bool} {y : Config}
    (h : Walk (atSlot 2 (w++if x then [true] else [])) k y) :
    Walk (atSlot 1 (x::w)) (k+1) y := by
  apply one (by intro h;cases h) (by rintro ⟨h,_⟩;cases h)
  cases x
  · simp only [Bool.false_eq_true,if_false,List.append_nil] at h
    exact h
  exact h

private theorem step2 {k : Nat} {w : Tape} {y : Config}
    (h : Walk (atSlot 3 (w++block)) k y) : Walk (atSlot 2 (true::w)) (k+1) y := by
  apply one (by intro h;cases h) (by rintro ⟨h,_⟩;cases h)
  exact h

private theorem step3 {k : Nat} {w : Tape} {y : Config}
    (h : Walk (atSlot 0 w) k y) : Walk (atSlot 3 (false::w)) (k+1) y := by
  apply one (by intro h;cases h) (by rintro ⟨_,h⟩;cases h)
  have p : next (atSlot 3 (false::w))=atSlot 0 w := by simp [next,atSlot,program];decide
  rw [p];exact h

private theorem runActive (w : Tape) :
    Walk (atSlot 2 (active n++w)) (4*n+1) (atSlot 3 (w++copies (n+1))) := by
  induction n generalizing w with
  | zero =>
    change Walk (atSlot 2 (true::w)) 1 (atSlot 3 (w++block))
    exact step2 (rest _)
  | succ n ih =>
    rw [show 4*(n+1)+1=4*n+1+1+1+1+1 by omega]
    change Walk (atSlot 2 (true::false::false::false::(active n++w))) _ _
    apply step2
    change Walk (atSlot 3 (false::false::false::((active n++w)++block))) _ _
    apply step3
    apply step0
    apply step1
    simp only [Bool.false_eq_true,if_false,List.append_nil]
    rw [List.append_assoc]
    have q := ih (w++block)
    rw [List.append_assoc,←show copies (n+1+1)=block++copies (n+1) from rfl] at q
    exact q

theorem schedule :
    Walk (CTS.initial program (raw n a b)) (index n) (atSlot 3 (payload n b)) := by
  rw [show index n=4*n+1+1+1 by unfold index;omega]
  change Walk (atSlot 0 (a::b::active n)) _ _
  exact step0 (step1 (runActive n _))

theorem reached :
    state program (raw n a b) (index n)=atSlot 3 (payload n b) := (schedule n a b).1

theorem path : Couple.Path target (raw n a b) (index n) := (schedule n a b).2

theorem marked : target.marked (state program (raw n a true) (index n)) := by
  rw [reached];exact ⟨rfl,rfl⟩

def loop (n : Nat) := atSlot 3 (copies (n+1))

theorem repeating : Walk (loop n) 4 (loop n) := by
  change Walk (atSlot 3 (false::true::false::true::copies n)) 4 (loop n)
  apply step3
  apply step0
  apply step1
  simp only [Bool.false_eq_true,if_false,List.append_nil]
  apply step2
  rw [shift];exact rest _

theorem recurring (k : Nat) : state program (raw n a false) (index n+4*k)=loop n := by
  induction k with
  | zero => exact reached n a false
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,state,Focus.Path.plus]
    unfold state at ih
    rw [ih]
    exact (repeating n).1

theorem sustained (j : Nat) :
    ¬halted (state program (raw n a false) j) ∧ ¬target.marked (state program (raw n a false) j) := by
  by_cases h : j<index n
  · exact path n a false j h
  obtain ⟨k,r,l,e⟩ : ∃k r : Nat,r<4 ∧ j=index n+4*k+r :=
    ⟨(j-index n)/4,(j-index n)%4,by omega,by omega⟩
  rw [e,state,Focus.Path.plus]
  have z := recurring n a k
  unfold state at z
  rw [z]
  exact (repeating n).2 r l

theorem source : Halts next target.marked (CTS.initial program (raw n a b)) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨i,h⟩ => (sustained n a i).2 h) Bool.false_ne_true
  exact iff_of_true ⟨_,marked n a⟩ rfl

end Rule30.Cable.Dual
