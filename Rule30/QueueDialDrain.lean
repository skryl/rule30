import Rule30.QueueDialBandResult

/-!
A three-phase cyclic program with two kinds of independent inputs.
Timing cells change the order of genuine writes. The second set of
bits writes one persistent triple per high. Every such triple is
recreated in the next generation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
open Corridor (table)
open Compass.Pulse (Word)
open Flare.Focus.Path (plus live)
open Train (ones)

def supply : Word := [true,false,false]
def token : Word := [false,false,true]
def carry : Word := [false,true,false]
def zero : Word := [false,false,false]

def copies (u : Word) : Nat → Word
  | 0 => []
  | k+1 => u ++ copies u k

def timing : Word → Word
  | [] => []
  | x::xs => (!x)::false::false::x::false::false::timing xs

def guards : Word → Word
  | [] => []
  | y::ys => false::y::false::guards ys

def word (xs : Word) (p : Nat) (ys : Word) :=
  timing xs ++ copies supply (p+1) ++ guards ys
def start (u : Word) := CTS.initial table u
def source (xs : Word) (p : Nat) (ys : Word) := start (word xs p ys)
def atStep (xs : Word) (p : Nat) (ys : Word) (k : Nat) :=
  iterateSource CTS.next (source xs p ys) k
def count (n p r : Nat) := 6*n+3*(p+1)+3*r
def cmd (n p r : Nat) := count n p r+3*(n+p)+2
def last (r : Nat) : CTS.Config table := ⟨⟨2,by decide⟩,true::copies carry r⟩

private def Group (u v : Word) :=
  ∀w:Word,iterateSource CTS.next (start (u++w)) u.length=start (w++v)

private theorem join {a b c d : Word} (u : Group a b) (v : Group c d) :
    Group (a++c) (b++d) := by
  intro w
  rw [List.length_append,List.append_assoc,plus,u,List.append_assoc,v,List.append_assoc]

private theorem blank : Group [] [] := by intro w;rw [List.append_nil];rfl
private theorem consume : Group token []  := by
  intro w
  simp [token,supply,zero,carry,start,CTS.initial,iterateSource,CTS.next,table]
private theorem emit : Group supply token  := by
  intro w
  simp [token,supply,zero,carry,start,CTS.initial,iterateSource,CTS.next,table]
private theorem keep : Group carry carry  := by
  intro w
  simp [token,supply,zero,carry,start,CTS.initial,iterateSource,CTS.next,table]
private theorem skip : Group zero []  := by
  intro w
  simp [token,supply,zero,carry,start,CTS.initial,iterateSource,CTS.next,table]

private theorem many {u v : Word} (a : Group u v) (n : Nat) :
    Group (copies u n) (copies v n) := by
  induction n with
  | zero => exact blank
  | succ k ih => exact join a ih

private theorem feed (xs : Word) : Group (timing xs) (copies token xs.length) := by
  induction xs with
  | nil => exact blank
  | cons b xs ih =>
    have q := join (join emit skip) ih
    cases b
    · simpa only [List.append_nil] using q
    exact join (join skip emit) ih

private theorem save (ys : Word) : Group (guards ys) (copies carry (ones ys)) := by
  induction ys with
  | nil => exact blank
  | cons b ys ih =>
    cases b
    · rw [ones,show false.toNat=0 by rfl,Nat.zero_add]
      exact join skip ih
    rw [ones,show true.toNat=1 by rfl,Nat.add_comm]
    exact join keep ih

private theorem concat (u : Word) (n m : Nat) :
    copies u n ++ copies u m=copies u (n+m) := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [copies,List.append_assoc,ih,Nat.succ_add,copies]

private theorem copiesLength (u : Word) (n : Nat) :
    (copies u n).length=u.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

variable (xs : Word) (p : Nat) (ys : Word)

theorem size : (word xs p ys).length=count xs.length p ys.length := by
  have a : (timing xs).length=6*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp only [timing,List.length_cons,ih];omega
  have b : (guards ys).length=3*ys.length := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [guards,List.length_cons,ih];omega
  rw [word,List.length_append,List.length_append,a,b,copiesLength]
  rfl

theorem written :
    atStep xs p ys (count xs.length p ys.length)=
    start (copies token (xs.length+p+1) ++ copies carry (ones ys)) := by
  have q := join (join (feed xs) (many emit (p+1))) (save ys)
  rw [concat,←Nat.add_assoc] at q
  have z := q []
  rw [List.append_nil,List.nil_append] at z
  rw [atStep,←size xs p ys]
  exact z

theorem generated :
    atStep xs p ys (cmd xs.length p ys.length)=last (ones ys) := by
  let n := xs.length+p
  have c : copies token (n+1)=copies token n++token := by
    simpa [copies] using (concat token n 1).symm
  have u := many consume n
  have y : copies [] n=[] := by
    induction n with
    | zero => rfl
    | succ m ih => rw [copies,ih];rfl
  rw [y] at u
  have q := u (token++copies carry (ones ys))
  rw [List.append_nil,copiesLength] at q
  rw [cmd,atStep,plus,plus,←atStep,written,c,List.append_assoc]
  change iterateSource CTS.next
    (iterateSource CTS.next (start (copies token n ++ (token ++ copies carry (ones ys))))
      (token.length*n)) 2=_
  rw [q]
  rfl

theorem following :
    atStep xs p ys (cmd xs.length p ys.length+1)=start (copies carry (ones ys)) := by
  rw [atStep,plus,←atStep,generated,iterateSource,iterateSource]
  simp [last,start,CTS.next,CTS.initial,table]

private theorem permanent {s : CTS.Config table} {i t : Nat} (l : i≤t)
    (h : CTS.halted (iterateSource CTS.next s i)) :
    CTS.halted (iterateSource CTS.next s t) := by
  rw [show t=i+(t-i) by omega,plus]
  have z := h
  generalize e : iterateSource CTS.next s i = u at *
  have q : CTS.next u=u := by
    cases u with
    | mk p w =>
      change w=[] at z
      rw [z]
      rfl
  induction (t-i) with
  | zero => exact z
  | succ j ih => rw [iterateSource,q];exact ih

theorem alive : live table (word xs p ys) (cmd xs.length p ys.length+1) := by
  intro i l h
  have q : CTS.halted (atStep xs p ys (cmd xs.length p ys.length)) :=
    permanent (Nat.le_of_lt_succ l) h
  rw [generated] at q
  exact List.cons_ne_nil _ _ q

private theorem productive {m : Nat} (l : 0<m) (i : Nat) :
    ¬CTS.halted (iterateSource CTS.next (start (copies carry m)) i) := by
  let w := copies carry m
  have a : 0<w.length := by unfold w;rw [copiesLength,show carry.length=3 by rfl];omega
  have e : iterateSource CTS.next (start w) w.length=start w := by
    simpa using (many keep m [])
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : i≤w.length
    · intro z
      have q := permanent b z
      rw [e] at q
      change w=[] at q
      simp [q] at a
    rw [show i=w.length+(i-w.length) by omega,plus,e]
    exact ih _ (by omega)

theorem forever (l : 0<ones ys) (i : Nat) : ¬CTS.halted (atStep xs p ys i) := by
  let k := cmd xs.length p ys.length+1
  by_cases a : i<k
  · exact alive xs p ys _ a
  rw [show i=k+(i-k) by omega,atStep,plus,←atStep,show k=cmd xs.length p ys.length+1 by rfl,
    following]
  exact productive l _

theorem verdict : Halts CTS.next CTS.halted (source xs p ys) ↔ ones ys=0 := by
  constructor
  · rintro ⟨i,h⟩
    exact Nat.eq_zero_of_not_pos (fun l => forever xs p ys l i h)
  intro z
  refine ⟨cmd xs.length p ys.length+1,?_⟩
  rw [←atStep,following,z]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
