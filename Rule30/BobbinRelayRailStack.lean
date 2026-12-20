import Rule30.BobbinRelayRailPermute

/-!
Two live parity accumulators. In a fourteen-instruction frame each
operand occurs once. The opcode occurs twice. The sixth instruction
deposits the new pair and opcode in three consecutive cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
open RingScan Shadow.Control
set_option Elab.async false

abbrev Pair := Bool × Bool
abbrev Input := Bool × Bool × Bool
abbrev Frames := Nat → Input

def add (p : Pair) (u : Input) : Pair := (p.1 ^^ u.1,p.2 ^^ u.2.1)
def op (u : Input) : Bool := u.2.2

def encode (p : Pair) : State :=
  if p.1 then if p.2 then 2 else 4 else if p.2 then 3 else 1

def pre (u : Input) : Word := [false,u.1,true,true,u.2.1]
def block (u : Input) : Word :=
  pre u ++ [op u,false,false,false,false,false,op u,true,true]

def pin (u : Input) : Nat → Bool
  | 1 => u.1
  | 4 => u.2.1
  | 5 | 11 => op u
  | 2 | 3 | 12 | 13 => true
  | _ => false

def program (f : Frames) : Program := fun i => pin (f (i/14)) (i%14)

def sum (p : Pair) (f : Frames) : Nat → Pair
  | 0 => p
  | j+1 => add (sum p f j) (f j)

def mark (j : Nat) := 14*j+6
def off (b : Bool) := if b then 5 else 3
def ray (f : Frames) (j : Nat) := 36*mark j+off (op (f j))

def slice (x : Tape) (i : Nat) : Bits := (x i,x (i+1),x (i+2))

def record (p : Pair) (f : Frames) (j : Nat) : Bits :=
  ((sum p f (j+1)).1,(sum p f (j+1)).2,op (f j))

theorem deposit (p : Pair) (u : Input) :
    let a := act (op u) (eval (pre u) (encode p))
    slice (register (op u) a) (off (op u))=((add p u).1,(add p u).2,op u) ∧
    eval (block u) (encode p)=encode (add p u) := by
  rcases p with ⟨r,s⟩
  rcases u with ⟨x,y,b⟩
  decide +revert +kernel

theorem aligned (f : Frames) (j r : Nat) (l : r<14) :
    program f (14*j+r)=pin (f j) r := by
  rw [program,show (14*j+r)/14=j by omega,show (14*j+r)%14=r by omega]

theorem loaded (f : Frames) (j : Nat) :
    installed (program f) (14*j) (pre (f j)) ∧
    installed (program f) (14*j) (block (f j)) := by
  have h : program f (14*j)=false := aligned f j 0 (by decide)
  simp only [block,pre,List.cons_append,List.nil_append,installed,h,
    aligned f j 1 (by decide),aligned f j 2 (by decide),aligned f j 3 (by decide),
    aligned f j 4 (by decide),aligned f j 5 (by decide),aligned f j 6 (by decide),
    aligned f j 7 (by decide),aligned f j 8 (by decide),aligned f j 9 (by decide),
    aligned f j 10 (by decide),aligned f j 11 (by decide),aligned f j 12 (by decide),
    aligned f j 13 (by decide),Nat.add_assoc]
  simp [pin]

theorem accumulate (p : Pair) (f : Frames) (j : Nat) :
    value (encode p) (program f) (14*j)=encode (sum p f j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have len : (block (f j)).length=14 := rfl
    have e := segment _ (encode p) _ _ (loaded f j).2
    rw [len,ih,(deposit _ _).2] at e
    rw [show 14*(j+1)=14*j+14 by omega,e];rfl

theorem beforeWrite (p : Pair) (f : Frames) (j : Nat) :
    value (encode p) (program f) (14*j+5)=eval (pre (f j)) (encode (sum p f j)) := by
  rw [←accumulate]
  exact segment _ _ _ _ (loaded f j).1

theorem precise (a : State) (f : Program) (j i : Nat) (l : i<36) :
    passes (seed a f) (3*(j+1)) (36*(j+1)+i)=
      register (f j) (act (f j) (value a f j)) i := by
  let x := passes (seed a f) (3*j)
  have h : Live x j (value a f j) f := running _ _ _
  obtain ⟨t,k⟩ := h
  rw [expose f j] at k
  have eq (i : Nat) (hi : i<36) : drop x (36*j+36) i=mask (f j) i :=
    (congrFun k i).trans (if_pos hi)
  have e := congrFun (read x (36*j+36)) i
  rw [t.carries,compare eq _ l,output _ _ _ l] at e
  rw [show 3*(j+1)=3*j+3 by omega,passes_add,show 36*(j+1)=36*j+36 by omega]
  exact e

theorem stored (p : Pair) (f : Frames) (j : Nat) :
    slice (passes (seed (encode p) (program f)) (3*mark j)) (ray f j)=record p f j := by
  have e (i : Nat) (hi : i<36) :
      passes (seed (encode p) (program f)) (3*mark j) (36*mark j+i)=
      register (op (f j)) (act (op (f j)) (eval (pre (f j)) (encode (sum p f j)))) i := by
    have g := precise (encode p) (program f) (14*j+5) i hi
    rw [beforeWrite,aligned f j 5 (by decide)] at g
    exact g
  have h : off (op (f j))≤5 := by unfold off;split <;> decide
  rw [slice,ray,e _ (by omega),Nat.add_assoc,Nat.add_assoc (36*mark j) _ 2,
    e _ (by omega),e _ (by omega)]
  exact (deposit (sum p f j) (f j)).1

theorem common {f g : Frames} {k : Nat} (eq : ∀ i≥k,f i=g i)
    (p q : Pair) (i : Nat) (hi : 36+588*k≤i) :
    seed (encode p) (program f) i=seed (encode q) (program g) i := by
  apply Rail.common (k:=14*k) _ _ _ _ (by omega)
  intro m h
  rw [program,program,eq _ (by omega)]

theorem exterior {f : Frames} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    ∃ b r, 0<r ∧ ∀ p, Repeats (seed (encode p) (program f)) b r := by
  have h (i : Nat) : program f (14*j+14*k+i)=program f (14*j+i) := by
    rw [program,program,show (14*j+14*k+i)/14=j+k+i/14 by omega,
      show (14*j+i)/14=j+i/14 by omega,cycle,
      show (14*j+14*k+i)%14=(14*j+i)%14 by omega]
  obtain ⟨b,r,hp,s⟩ := Rail.exterior (by omega) h
  exact ⟨b,r,hp,fun p => s (encode p)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
