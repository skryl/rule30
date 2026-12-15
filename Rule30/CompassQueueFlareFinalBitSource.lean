import Rule30.Simulation

/-!
A six-phase cyclic tag system whose final singleton is generated
after arbitrarily many complete passes through the queue. The one
branch keeps writing its own singleton forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
set_option Elab.async false

def program : CTS.Program where
  size := 6
  positive := by decide
  rules i := [[true,false],[true,true],[],[false,true],[],[false]][i.val]!

abbrev Word := List Bool
def start (w : Word) := CTS.initial program w
def state (w : Word) (t : Nat) := iterateSource CTS.next (start w) t
def trial (w : Word) (k : Nat) := state w (6*k)

def pairs : Nat → Word
  | 0 => []
  | n+1 => [true,false]++pairs n

def tape (a b : Nat) := pairs a++[true,true]++pairs b

def left : Nat → Bool → Nat
  | 0,b => if b then 3 else 9
  | d+1,b => 3*(left d b-1)

def right : Nat → Bool → Nat
  | 0,b => if b then 7 else 1
  | d+1,b => 3*right d b+2

def size : Nat → Nat
  | 0 => 11
  | d+1 => 3*(size d-1)

def rounds : Nat → Nat
  | 0 => 7
  | d+1 => (size d-1)+rounds d

def input (d : Nat) (b : Bool) := tape (left d b) (right d b)

theorem sizes (d : Nat) (b : Bool) : 2≤left d b ∧ left d b+1+right d b=size d := by
  induction d with
  | zero => cases b <;> decide
  | succ d ih => rw [left,right,size];omega

theorem lengthPairs (n : Nat) : (pairs n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pairs,List.length_append,ih];simp;omega

theorem length (d : Nat) (b : Bool) : (input d b).length=2*size d := by
  have := sizes d b
  simp only [input,tape,List.length_append,lengthPairs,List.length_cons,List.length_nil]
  omega

theorem growth (d : Nat) :
    11+d≤size d ∧ 7+d≤rounds d ∧ 2*size d<6*rounds d := by
  induction d with
  | zero => decide
  | succ d ih => rw [size,rounds];omega

theorem join (a b : Nat) : pairs a++pairs b=pairs (a+b) := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [pairs,List.append_assoc,ih,Nat.succ_add];rfl

theorem add (s : CTS.Config program) (u v : Nat) :
    iterateSource CTS.next s (u+v)=iterateSource CTS.next (iterateSource CTS.next s u) v := by
  induction u generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

def Path (w : Word) (n : Nat) (v : Word) :=
  trial w n=start v ∧ ∀ j<n,(trial w j).tape.head?=some true

variable {w v y : Word} {n k : Nat}

theorem advance (a : trial w n=start v) (t : Nat) : state w (6*n+t)=state v t := by
  rw [state,add,show iterateSource CTS.next _ _=_ from a];rfl

theorem Path.after (h : Path w n v) (k : Nat) : trial w (n+k)=trial v k := by
  rw [trial,Nat.mul_add,advance h.1];rfl

theorem Path.link (h : Path w n v) (g : Path v k y) : Path w (n+k) y := by
  refine ⟨(h.after _).trans g.1,?_⟩
  intro j hj
  by_cases e : j<n
  · exact h.2 _ e
  rw [show j=n+(j-n) by omega,h.after]
  exact g.2 _ (by omega)

/-- A block of three 10 pairs emits one 10. -/
theorem neutral (w : Word) : Path (pairs 3++w) 1 (w++pairs 1) := by
  constructor
  · simp [trial,state,start,CTS.initial,iterateSource,CTS.next,program,pairs,List.append_assoc]
    decide
  intro j h
  rw [show j=0 by omega]
  rfl

/-- The exceptional block 11 10 10 emits 10 11. -/
theorem selected (w : Word) : Path ([true,true]++(pairs 2++w)) 1 (w++([true,false,true,true])) := by
  constructor
  · simp [trial,state,start,CTS.initial,iterateSource,CTS.next,program,pairs,List.append_assoc]
    decide
  intro j h
  rw [show j=0 by omega]
  rfl

theorem pass (n : Nat) (w : Word) : Path (pairs (3*n)++w) n (w++pairs n) := by
  induction n generalizing w with
  | zero =>
    simp only [Nat.mul_zero,pairs,List.nil_append,List.append_nil]
    exact ⟨rfl,by intro j h;omega⟩
  | succ n ih =>
    have h := neutral (pairs (3*n)++w)
    rw [←List.append_assoc,join,List.append_assoc] at h
    have g := h.link (ih (w++pairs 1))
    rwa [List.append_assoc,join,show 3+3*n=3*(n+1) by omega,Nat.add_comm 1 n] at g

theorem full (a b : Nat) :
    Path (tape (3*a) (3*b+2)) (a+1+b) (tape (a+1) b) := by
  have p := pass a ([true,true]++(pairs 2++pairs (3*b)))
  rw [←List.append_assoc,join,show 2+3*b=3*b+2 by omega] at p
  have s := selected (pairs (3*b)++pairs a)
  rw [←List.append_assoc (pairs 2),join,
    show 2+3*b=3*b+2 by omega,←List.append_assoc [true,true]] at s
  have g := p.link s
  rw [List.append_assoc (pairs (3*b))] at g
  have f := g.link (pass b (pairs a++[true,false,true,true]))
  rw [show [true,false,true,true]=pairs 1++[true,true] by rfl,
    ←List.append_assoc (pairs a),join] at f
  exact f

theorem rewrite (d : Nat) (b : Bool) :
    Path (input (d+1) b) (size d-1) (input d b) := by
  have s := sizes d b
  have g := full (left d b-1) (right d b)
  rw [show left d b-1+1=left d b by omega,show left d b+right d b=size d-1 by omega] at g
  exact g

set_option maxHeartbeats 2000000 in
theorem base (b : Bool) : Path (input 0 b) 7 [b] := by
  have p : ∀ c : Bool, (trial (input 0 c) 7).phase.val=0 ∧
      (trial (input 0 c) 7).tape=[c] ∧
      ∀ j : Fin 7, (trial (input 0 c) j.val).tape.head?=some true := by decide +kernel
  have a := p b
  refine ⟨?_,fun j h => a.2.2 ⟨j,h⟩⟩
  have r := a.1
  have z := a.2.1
  generalize trial (input 0 b) 7=s at r z ⊢
  rcases s with ⟨⟨u,l⟩,w⟩
  change u=0 at r
  change w=[b] at z
  subst u w
  rfl

theorem reach (d : Nat) (b : Bool) : Path (input d b) (rounds d) [b] := by
  induction d with
  | zero => exact base b
  | succ d ih => exact (rewrite d b).link ih

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
