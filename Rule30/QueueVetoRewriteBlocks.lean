import Rule30.QueueVetoGeneratedControl

/-! The command prefix 0001010 at phase zero serves as a short
source guard. A block proof covers all intermediate commands,
including every command in the recurring alternative. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

def token : Word := [true,false,true]
def space : Word := [false,false,false]
def twins : Word := [true,true]
def pair := space++token
def echo := token++token
def blank := space++space
def loop := blank++echo

def program : CTS.Program :=
  ⟨2,by decide,fun i => if i.val=0 then token else space⟩

abbrev Config := CTS.Config program
def first (w : Word) := CTS.initial program w
def second (w : Word) : Config := ⟨⟨1,by decide⟩,w⟩

def starts : Word → Bool
  | false::false::false::true::false::true::false::_ => true
  | _ => false
def test (s : Config) := s.phase.val==0 && starts s.tape
def marked (s : Config) := test s=true
def Walk (s : Config) (k : Nat) (q : Config) :=
  iterateSource CTS.next s k=q ∧ ∀ i<k,test (iterateSource CTS.next s i)=false

theorem Walk.thenDo {s u v : Config} {m n : Nat} (a : Walk s m u) (b : Walk u n v) :
    Walk s (m+n) v := by
  constructor
  · rw [plus,a.1,b.1]
  intro i h
  by_cases l : i<m
  · exact a.2 i l
  rw [show i=m+(i-m) by omega,plus,a.1]
  exact b.2 _ (by omega)

def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w++copies w n

theorem snoc (w : Word) (n : Nat) : copies w n++w=copies w (n+1) := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.append_assoc,ih];rfl

def Block (q : Word → Config) (x y : Word) (k : Nat) :=
  ∀ w, Walk (q (x++w)) k (q (w++y))

theorem Block.all {q : Word → Config} {x y : Word} {k : Nat} (h : Block q x y k)
    (m : Nat) (w : Word) :
    Walk (q (copies x m++w)) (k*m) (q (w++copies y m)) := by
  induction m generalizing w with
  | zero =>
    simp [Walk,copies,iterateSource]
  | succ m ih =>
    rw [copies,List.append_assoc,Nat.mul_succ,Nat.add_comm]
    have t := (h (copies x m++w)).thenDo (by
      rw [List.append_assoc]
      exact ih (w++y) : Walk _ (k*m) (q ((w++y)++copies y m)))
    rw [List.append_assoc] at t
    exact t

theorem Block.cycle {q : Word → Config} {x y : Word} {k : Nat} (h : Block q x y k)
    (m : Nat) : Walk (q (copies x m)) (k*m) (q (copies y m)) := by
  simpa using h.all m []

private theorem ah (w : Word) : CTS.next (first (true::w))=second (w++token) := rfl
private theorem al (w : Word) : CTS.next (first (false::w))=second w := rfl
private theorem bh (w : Word) : CTS.next (second (true::w))=first (w++space) := by
  simp [CTS.next,first,second,program,CTS.initial]
private theorem bl (w : Word) : CTS.next (second (false::w))=first w := by
  simp [CTS.next,first,second,program,CTS.initial]

theorem letters : Block second twins pair 2 := by
  intro w
  constructor
  · simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc]
  intro i h
  have e : i=0 ∨ i=1 := by omega
  rcases e with rfl|rfl <;>
    simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc] <;> rfl

theorem send : Block second pair echo 6 := by
  intro w
  constructor
  · simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc]
  intro i h
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc] <;> rfl

theorem double : Block second echo loop 6 := by
  intro w
  constructor
  · simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc]
  intro i h
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc] <;> rfl

theorem cycle : Block second loop loop 12 := by
  intro w
  constructor
  · simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc]
  intro i h
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc] <;> rfl

theorem lead (w : Word) : Walk (first (token++w)) 3 (second (w++echo)) := by
  constructor
  · simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc]
  intro i h
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;>
    simp [iterateSource,ah,al,bh,bl,loop,blank,echo,pair,twins,token,space,List.append_assoc] <;> rfl


theorem broken (w : Word) :
    iterateSource CTS.next (first (pair++w)) 6=first (w++blank) := by
  simp [iterateSource,ah,al,bh,bl,blank,pair,token,space,List.append_assoc]

theorem empty (w : Word) :
    iterateSource CTS.next (first (blank++w)) 6=first w := by
  simp [iterateSource,ah,al,bh,bl,blank,space]

theorem brokenAll (m : Nat) (w : Word) :
    iterateSource CTS.next (first (copies pair m++w)) (6*m)=
      first (w++copies blank m) := by
  induction m generalizing w with
  | zero => simp [copies,iterateSource]
  | succ m ih =>
    rw [copies,List.append_assoc,Nat.mul_succ,Nat.add_comm,plus,broken,
      List.append_assoc,ih,List.append_assoc];rfl

theorem emptyAll (m : Nat) :
    iterateSource CTS.next (first (copies blank m)) (6*m)=first [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [copies,Nat.mul_succ,Nat.add_comm,plus,empty,ih]

theorem last (w : Word) : Walk (second (false::w)) 1 (first w) := by
  refine ⟨bl w,?_⟩
  intro i h
  have : i=0 := by omega
  rw [this];rfl

end Rule30.QueueVeto.Rewrite
