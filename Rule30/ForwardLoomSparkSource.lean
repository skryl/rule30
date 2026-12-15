import Rule30.ForwardLoomSparkCell

/-! A four-slot cyclic tag program with a genuine nonregular
exhaustion problem. In pairs of tape cells, U copies on even
pair indices and V on odd pair indices. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (plus)

def token (b : Bool) : Word := [b,!b]
def U := token true
def V := token false

def program : CTS.Program where
  size := 4
  positive := by decide
  rules i := if i.val=0 then U else if i.val=3 then V else []

def group (b : Bool) : Nat → Word
  | 0 => []
  | n+1 => token b++group b n

def tape (m n : Nat) := group true m++group false n
abbrev State := CTS.Config program
def cfg (p : Nat) (w : Word) : State := ⟨⟨(2*p)%4,by change (2*p)%4<4;omega⟩,w⟩
def atStep (s : State) := iterateSource CTS.next s

theorem add (s : State) (u v : Nat) :
    atStep s (u+v)=atStep (atStep s u) v := plus ..

theorem same {p q : Nat} (h : p%2=q%2) (w : Word) : cfg p w=cfg q w := by
  unfold cfg
  congr 1
  apply Fin.ext
  exact show 2*p%4=2*q%4 by omega

theorem join (b : Bool) (m n : Nat) : group b (m+n)=group b m++group b n := by
  induction m with
  | zero => simp [group]
  | succ m ih =>
    rw [Nat.succ_add,group,group,ih,List.append_assoc]

theorem groupSize (b : Bool) (n : Nat) : (group b n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [group,List.length_append,ih];simp [token];omega

theorem length (m n : Nat) : (tape m n).length=2*(m+n) := by
  rw [tape,List.length_append,groupSize,groupSize];omega

def extra (p : Nat) (b : Bool) := if b then 1-p%2 else p%2
def count (p : Nat) (b : Bool) (n : Nat) := (n+extra p b)/2

theorem pair (p : Nat) (b : Bool) (w : Word) :
    atStep (cfg p (token b++w)) 2=cfg (p+1) (w++group b (extra p b)) := by
  obtain e|e : p%2=0 ∨ p%2=1 := by omega
  · rw [same (q:=0) (by omega),same (p:=p+1) (q:=1) (by omega),extra,e]
    cases b <;> simp [atStep,iterateSource,CTS.next,cfg,program,token,U,V,group]
  rw [same (q:=1) (by omega),same (p:=p+1) (q:=0) (by omega),extra,e]
  cases b <;> simp [atStep,iterateSource,CTS.next,cfg,program,token,U,V,group] <;> decide

theorem countStep (p n : Nat) (b : Bool) :
    count p b (n+1)=extra p b+count (p+1) b n := by
  cases b <;> simp [count,extra] <;> omega

theorem sweep (p : Nat) (b : Bool) (n : Nat) (w : Word) :
    atStep (cfg p (group b n++w)) (2*n)=cfg (p+n) (w++group b (count p b n)) := by
  induction n generalizing p w with
  | zero =>
    have a : count p b 0=0 := by cases b <;> simp [count,extra] <;> omega
    rw [a,group,List.append_nil,List.nil_append,Nat.mul_zero,Nat.add_zero];rfl
  | succ n ih =>
    rw [group,List.append_assoc,show 2*(n+1)=2+2*n by omega,add,pair,
      List.append_assoc,ih,countStep,join,List.append_assoc,show p+1+n=p+(n+1) by omega]

theorem pass (p m n : Nat) :
    atStep (cfg p (tape m n)) (2*(m+n))=
      cfg (p+m+n) (tape (count p true m) (count (p+m) false n)) := by
  rw [tape,Nat.mul_add,add,sweep,sweep];rfl

end Rule30.ForwardLoom.Spark.Source
