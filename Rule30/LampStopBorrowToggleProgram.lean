import Rule30.LampStopBorrowToggleDeck
import Rule30.LampStopBorrowToggleValid

/-!
The installed program uses the zero branch of each instruction in
isolation. The actual sequence of states is used only in the correctness
theorem. In particular the compiler never takes the parity of a prefix.
-/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

abbrev Program := Nat → Bool

def phase (n : Nat) : Fin 4 := ⟨n%4,by omega⟩
def before (op : Bool) (i : Fin 4) : Word :=
  if i.val=0 then initial false else pulse op false (i-1)
def instruction (op : Bool) (i : Fin 4) := (before op i, pulse op false i)
def tape (f : Program) : Deck := fun n => instruction (f (n/4)) (phase n)
def board (f : Program) (s : Bool) := face (initial s) (stock (tape f) 0)

def value (f : Program) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => value f s k ^^ f k
def record (f : Program) (s : Bool) : Source
  | 0 => initial s
  | n+1 => pulse (f (n/4)) (value f s (n/4)) (phase n)

variable {f : Program} {s : Bool} {n p : Nat}

theorem legal (f : Program) (s : Bool) : Legal (record f s) := by
  intro n
  cases n
  · exact valid false s 3
  exact valid _ _ _

theorem code (f : Program) (s : Bool) (k : Nat) :
    (record f s (4*k)).code=(initial (value f s k)).code := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [show 4*(k+1)=4*k+3+1 by omega,record,show (4*k+3)/4=k by omega,
      show phase (4*k+3)=3 by apply Fin.ext;change (4*k+3)%4=3;omega,value,returns]

theorem raw (f : Program) (s : Bool) (k : Nat) :
    (record f s (4*k)).bits.testBit 4=value f s k := by
  cases k with
  | zero => rw [Nat.mul_zero,record,value];cases s <;> decide
  | succ k =>
    rw [show 4*(k+1)=4*k+3+1 by omega,record,show (4*k+3)/4=k by omega,
      show phase (4*k+3)=3 by apply Fin.ext;change (4*k+3)%4=3;omega,value]
    cases f k <;> cases value f s k <;> rfl

theorem common (f : Program) (a b : Bool) (i : Int) (l : i< -23) :
    board f a i=board f b i := by rw [board,board,face,face,if_pos l,if_pos l]

theorem blank (f : Program) (s : Bool) (i : Int) (l : 0<i) :
    board f s i=false := by rw [board,face,if_neg (by omega),if_neg (by omega)]

theorem cycle (h : ∀k,n≤k → f (k+p)=f k) :
    ∀k,4*n≤k → tape f (k+4*p)=tape f k := by
  intro k r
  rw [tape,tape,show (k+4*p)/4=k/4+p by omega,h _ (by omega),
    show phase (k+4*p)=phase k by apply Fin.ext;unfold phase;dsimp;omega]

theorem independent (f g : Program) (n : Nat) (h : f n=g n) (i : Nat) (l : i<4) :
    tape f (4*n+i)=tape g (4*n+i) := by
  rw [tape,tape,show (4*n+i)/4=n by omega,h]

end Rule30.LampStop.Borrow.Toggle
