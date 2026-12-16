import Rule30.TagRelayApexShuttleCount

/-! Ten register roles suffice. Three hold the unstarted scan and
its two possible first observations. Six are completed pairs. The
tenth is the absorbing empty state. Completed live pairs circulate
while later input positions pass. This keeps the loader usable even
after the source has started. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open ForwardLoom.Bobbin.Fifo (Digit State pop)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

def role (i : Nibble) := [0,3,5,8,9,10,11,12,14,15].contains i
def back (j : Nibble) : Nibble :=
  [3,10,9,10,10,0,12,10,10,14,8,10,10,11,5,15][j.val]!

def waiting : Nibble := 10
def stored (b : Bool) : Nibble := if b then 12 else 9
def finish (a : Digit) (b : Bool) : Nibble :=
  if a=4 then (if b then 11 else 15)
  else if a=2 then (if b then 14 else 0)
  else if b then 3 else 8

def rotate (i : Nibble) : Nibble :=
  if i=8 then 3 else if i=3 then 14 else if i=14 then 0 else if i=0 then 8 else i

def spins (i : Nibble) : Nat → Nibble
  | 0 => i
  | n+1 => rotate (spins i n)

def rewind (n : Nat) := (4-n%4)%4

def marker (a : Digit) (b : Bool) (d : Nat) (i : Nibble) :=
  if i=waiting then stored b
  else if i=stored false ∨ i=stored true then spins (finish a (i==stored true)) (rewind d)
  else rotate i

/-- The command sees one literal, its location and the input length. -/
def move (width j : Nat) (u : Bool) (i : Nibble) :=
  if u then marker (first j) (second j==2) (width-(j+1)) i else rotate i

/-- Landing 11 is unused on ordinary reads. It is the receipt
for a cleared mark on stored X, and supplies the XX alternative. -/
def response (width j : Nat) (u : Bool) (t : Nibble) :=
  if t=11 then spins (finish 1 false) (rewind (width-(j+1)))
  else move width j u (back t)

def key (width j : Nat) (u : Bool) : Table := fun m b =>
  response width j u (arrive (encode m) b)

def act (f : Table) (i : Nibble) := choose f (arrive i (sense i))

def Clear (i : Nibble) := role i=true ∧ i≠5
instance (i : Nibble) : Decidable (Clear i) := by unfold Clear;infer_instance

theorem recover (i : Nibble) (a : role i=true) : back (arrive i (sense i))=i :=
  by decide +revert +kernel

theorem use_key (width j : Nat) (u : Bool) (i : Nibble) (a : role i=true) :
    act (key width j u) i=move width j u i := by
  have h : arrive i (sense i)≠11 :=
    (by decide +kernel : ∀q : Nibble,role q=true → arrive q (sense q)≠11) i a
  rw [act,choose,key,Pin.onto,response,if_neg h,recover _ a]

theorem alternative (w j : Nat) (u : Bool) :
    choose (key w j u) (arrive (stored false) false)=
      spins (finish 1 false) (rewind (w-(j+1))) := by
  rw [choose,key,Pin.onto,response,if_pos (by decide)]

theorem plus_spins (i : Nibble) (m n : Nat) :
    spins i (m+n)=spins (spins i m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,spins,ih,spins]

theorem loop (i : Nibble) (k : Nat) : spins i (4*k)=i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,plus_spins,ih]
    exact (by decide +kernel : ∀q : Nibble,spins q 4=q) _

theorem returned (i : Nibble) (k : Nat) : spins (spins i (rewind k)) k=i := by
  rw [←plus_spins,show rewind k+k=4*((k+3)/4) by unfold rewind;omega,loop]

theorem clear_rotate (i : Nibble) (h : Clear i) : Clear (rotate i) := by decide +revert +kernel

theorem clear_spins (i : Nibble) (h : Clear i) (m : Nat) : Clear (spins i m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact clear_rotate _ ih

theorem clear (w j : Nat) (u : Bool) (i : Nibble) (h : Clear i) : Clear (move w j u i) := by
  rw [move]
  split
  · rw [marker]
    split
    · exact (by decide +kernel : ∀b : Bool,Clear (stored b)) _
    split
    · exact clear_spins _ ((by decide +kernel : ∀a : Digit,∀b : Bool,Clear (finish a b)) _ _) _
    exact clear_rotate _ h
  exact clear_rotate _ h

theorem finish_correct (a b : Digit) (l : a=1 ∨ a=2 ∨ a=4) (u : b=1 ∨ b=2) :
    used 0 (finish a (b==2))=true ∧ fifo 0 (finish a (b==2))=⟨0,[a,b]⟩ :=
  by decide +revert +kernel

def read (width : Nat) : Nat → Nibble → Word → Nibble
  | _,i,[] => i
  | t,i,u::us => read width (t+1) (move width t u i) us

theorem read_append (w t : Nat) (i : Nibble) (x y : Word) :
    read w t i (x++y)=read w (t+x.length) (read w t i x) y := by
  induction x generalizing t i with
  | nil => rfl
  | cons b x ih =>
    rw [List.cons_append,read,ih,read,List.length_cons,show t+1+x.length=t+(x.length+1) by omega]

theorem read_zero (w t : Nat) (i : Nibble) (n : Nat) : read w t i (zeros n)=spins i n := by
  induction n generalizing t i with
  | zero => rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,read,←zeros,ih,show move w t false i=rotate i from rfl]
    rw [show n+1=1+n by omega,plus_spins]
    rfl

theorem fixed (i : Nibble) (h : rotate i=i) (n : Nat) : spins i n=i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spins,ih,h]

theorem collected (l m r : Nat) :
    read (l+m+r+2) 0 waiting (records r m l)=finish (first (r+1+m)) (second r==2) := by
  have p (j w : Nat) : move w j true waiting=stored (second j==2) := by
    rw [move,if_pos rfl,marker,if_pos rfl]
  have q (j w : Nat) (b : Bool) : move w j true (stored b)=
      spins (finish (first j) b) (rewind (w-(j+1))) := by
    cases b <;> simp [move,marker,stored,waiting]
  rw [records,read_append,read_zero,fixed _ rfl,zeros_length,Nat.zero_add,read,p,
    read_append,read_zero,fixed _ ((by decide +kernel : ∀b : Bool,rotate (stored b)=stored b) _),
    zeros_length,read,q,read_zero,show l+m+r+2-(r+1+m+1)=l by omega,returned]

end Rule30.TagRelay.Apex.Pin.Shuttle.Load
