import Rule30.CompassQueueBinaryPath

/-! The fixed program (10,100). Each input bit a controls an ordinary
a0 slot, before a final 1 or 10. Only the first case writes 100,
from a one generated in the preceding pass. The second case cycles
through infinitely many ordinary writes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state live successor)

def normal : Word := [true,false]
def alarm : Word := [true,false,false]
def program : Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then normal else alarm

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 3
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then normal else alarm).length≤3
    split <;> decide

def ready0 (w : Word) := initial program w
def ready1 (w : Word) : Config program := ⟨⟨1,by decide⟩,w⟩
def offer (b : Bool) : Word := if b then normal else []

def pair : Nat → Word
  | 0 => []
  | n+1 => true::false::pair n

def slots : Word → Word
  | [] => []
  | b::w => b::false::slots w

def weight : Word → Nat
  | [] => 0
  | b::w => b.toNat+weight w

def tape (u : Word) (b : Bool) := slots u++(if b then [true] else normal)
def stateAt (u : Word) (b : Bool) := state program (tape u b)
def writer (u : Word) := 2*u.length+1
def stepNo (u : Word) := writer u+1
def tail (u : Word) := false::pair (weight u)
def result (u : Word) := tail u++alarm
def clean (s : Config program) := ¬halted s ∧ ¬target.marked s

variable (u v : Word) (b : Bool)

theorem pairRight (n : Nat) : pair n++normal=pair (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pair,List.cons_append,List.cons_append,ih];rfl

theorem sizePair (n : Nat) : (pair n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pair,List.length_cons,List.length_cons,ih];omega

theorem size : (slots u).length=2*u.length := by
  induction u with
  | nil => rfl
  | cons _ u ih => rw [slots,List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem lengths : (tape u true).length=writer u ∧ (tape u false).length=stepNo u := by
  simp [tape,normal,size,writer,stepNo]

theorem extension : tape u false=tape u true++[false] := by
  rw [tape,tape,List.append_assoc]
  rfl

private theorem firstTwo (a : Bool) (w : Word) :
    next (ready0 (a::false::w))=ready1 (false::(w++offer a)) ∧
    next (next (ready0 (a::false::w)))=ready0 (w++offer a) ∧
    clean (ready0 (a::false::w)) ∧ clean (next (ready0 (a::false::w))) := by
  cases a <;> simp [ready0,ready1,next,initial,offer,program,clean,halted,Plan.Target.marked,target]
    <;> decide

theorem pass : state program (slots u++v) (2*u.length)=ready0 (v++pair (weight u)) ∧
    ∀ i<2*u.length,clean (state program (slots u++v) i) := by
  induction u generalizing v with
  | nil => simp [weight,pair,slots,state,iterateSource,ready0]
  | cons a u ih =>
    have h := firstTwo a (slots u++v)
    have g := ih (v++offer a)
    have eq (i : Nat) : state program (slots (a::u)++v) (2+i)=
        state program (slots u++(v++offer a)) i := by
      rw [state,state,Focus.Path.plus]
      change iterateSource next (next (next (ready0 (a::false::(slots u++v))))) i=_
      rw [h.2.1,List.append_assoc]
      rfl
    constructor
    · rw [List.length_cons,show 2*(u.length+1)=2+2*u.length by omega,eq,g.1,List.append_assoc,weight]
      cases a
      · simp [offer]
      rw [show true.toNat+weight u=weight u+1 by simp;omega]
      rfl
    intro i l
    rw [List.length_cons] at l
    rcases show i=0 ∨ i=1 ∨ ∃ r,i=2+r by
      by_cases t : i<2
      · omega
      exact .inr (.inr ⟨i-2,by omega⟩) with rfl|rfl|⟨r,rfl⟩
    · exact h.2.2.1
    · exact h.2.2.2
    rw [eq]
    exact g.2 _ (by omega)

theorem slot (a : Bool) :
    stateAt (u++a::v) b (2*u.length)=ready0 (a::false::(tape v b++pair (weight u))) ∧
    stateAt (u++a::v) b (2*u.length+1)=
      ready1 (false::((tape v b++pair (weight u))++offer a)) := by
  have q : tape (u++a::v) b=slots u++a::false::tape v b := by
    induction u with
    | nil => rfl
    | cons d u ih =>
      change d::false::tape (u++a::v) b=d::false::(slots u++a::false::tape v b)
      rw [ih]
  rw [stateAt,successor,q,(pass u _).1]
  exact ⟨rfl,(firstTwo a _).1⟩

theorem lastInput :
    stateAt u b (2*u.length)=ready0 ((if b then [true] else normal)++pair (weight u)) :=
  (pass ..).1

theorem ordinary :
    ∃ w, stateAt u b (2*u.length)=ready0 (true::w) ∧
      stateAt u b (writer u)=ready1 (w++normal) := by
  rw [writer,stateAt,successor]
  change ∃ w, stateAt u b _=_ ∧ next (stateAt u b _)=_
  rw [lastInput]
  cases b
  · exact ⟨_,rfl,rfl⟩
  exact ⟨_,rfl,rfl⟩

theorem generated : stateAt u true (writer u)=ready1 (true::tail u) := by
  rw [writer,stateAt,successor]
  change next (stateAt u true _)=_
  rw [lastInput]
  change ready1 (pair (weight u)++normal)=_
  rw [pairRight];rfl

theorem emitted : stateAt u true (stepNo u)=ready0 (result u) := by
  rw [stepNo,stateAt,successor]
  change next (stateAt u true _)=_
  rw [generated]
  simp [next,ready0,ready1,initial,program,result] <;> decide

theorem marked : target.marked (stateAt u true (writer u)) := by
  rw [generated]
  exact ⟨rfl,rfl⟩

theorem earlier (i : Nat) (l : i<writer u) : clean (stateAt u b i) := by
  by_cases q : i<2*u.length
  · exact (pass u _).2 _ q
  rw [show i=2*u.length by unfold writer at l;omega]
  obtain ⟨w,h,_⟩ := ordinary u b
  rw [h]
  exact ⟨(by intro g;cases g),fun g => (by have z : (0:Nat)=1 := congrArg Fin.val g.1;omega)⟩

theorem reached : live program (tape u true) (stepNo u) := by
  intro i l
  change ¬halted (stateAt u true i)
  rcases Nat.lt_or_eq_of_le (show i≤writer u by unfold stepNo at l;omega) with q|rfl
  · exact (earlier u true _ q).1
  rw [generated]
  intro h;cases h

theorem cycle (i : Nat) :
    stateAt u false (2*(u.length+i))=ready0 (pair (weight u+1)) ∧
    stateAt u false (2*(u.length+i)+1)=ready1 (false::pair (weight u+1)) := by
  have h (i : Nat) (g : stateAt u false (2*(u.length+i))=ready0 (pair (weight u+1))) :
      stateAt u false (2*(u.length+i)+1)=ready1 (false::pair (weight u+1)) := by
    rw [stateAt,successor]
    change next (stateAt u false _)=_
    rw [g]
    change ready1 (false::(pair (weight u)++normal))=_
    rw [pairRight]
  suffices v : stateAt u false (2*(u.length+i))=ready0 (pair (weight u+1)) from ⟨v,h i v⟩
  induction i with
  | zero => exact lastInput u false
  | succ i ih =>
    rw [show 2*(u.length+i.succ)=2*(u.length+i)+1+1 by omega,stateAt,successor]
    change next (stateAt u false _)=_
    rw [h i ih]
    simp [next,ready0,ready1,initial,program] <;> decide

theorem perpetualSource (i : Nat) : clean (stateAt u false i) := by
  by_cases l : i<writer u
  · exact earlier u false _ l
  unfold writer at l
  rcases show ∃ j,i=2*(u.length+j) ∨ i=2*(u.length+j)+1 from
      ⟨i/2-u.length,by omega⟩ with ⟨j,rfl|rfl⟩
  · rw [(cycle u j).1]
    exact ⟨(by intro h;cases h),fun g => (by have z : (0:Nat)=1 := congrArg Fin.val g.1;omega)⟩
  rw [(cycle u j).2]
  exact ⟨(by intro h;cases h),fun g => (by have z : some false=some true := g.2;contradiction)⟩

theorem unbounded (i : Nat) : live program (tape u false) i :=
  fun j _ => (perpetualSource u j).1

theorem decision : Halts next target.marked (initial program (tape u b)) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨i,h⟩ => (perpetualSource u i).2 h) (by decide)
  exact iff_of_true ⟨_,marked u⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
