import Rule30.WatchHeadCanalDualResult

/-! Four inputs per program, including both negative cases.
Increasing the repeated appendant gives arbitrarily long generated
positive tapes, and indefinitely growing negative companions. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open CTS (initial next halted)
open Dual (copies size block)

def program (n : Nat) : CTS.Program where
  size := 4
  positive := by decide
  rules j := if j.val=1 then [true] else if j.val=2 then copies (n+1) else []

def target (n : Nat) : Plan.Target where
  prog := program n
  mark := ⟨3,by change 3<4;decide⟩
  width := 4*(n+1)
  expands := by omega
  fits := by
    intro i
    change (if i.val=1 then [true] else if i.val=2 then copies (n+1) else []).length≤4*(n+1)
    split
    · simp;omega
    split
    · rw [size];omega
    simp

abbrev Tape := List Bool
abbrev Config (n : Nat) := CTS.Config (program n)
def slot (n i : Nat) (w : Tape) : Config n := ⟨⟨i%4,Nat.mod_lt _ (by decide)⟩,w⟩
def raw (a b : Bool) := [a,b,true]
def payload (n : Nat) (b : Bool) := (if b then [true] else [])++copies (n+1)
def loop (n k : Nat) := slot n 3 (copies (n+1+k*n))

variable (n : Nat) (a b : Bool)

theorem reached : state (program n) (raw a b) 3=slot n 3 (payload n b) := by
  cases a <;> cases b <;> rfl

theorem path : Couple.Path (target n) (raw a b) 3 := by
  intro i h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    cases a <;> cases b <;> exact ⟨(by intro e;cases e),by rintro ⟨e,_⟩;cases e⟩

theorem marked : (target n).marked (state (program n) (raw a true) 3) := by
  rw [reached]
  exact ⟨rfl,rfl⟩

theorem sizeAtMark : (state (program n) (raw a true) 3).tape.length=4*(n+1)+1 := by
  rw [reached]
  change (true::copies (n+1)).length=_
  rw [List.length_cons,size]

private theorem more (k m : Nat) : copies k++copies m=copies (k+m) := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.append_assoc,ih,Nat.succ_add];rfl

private theorem wrap (w : Tape) : next (slot n 3 (false::w))=slot n 0 w := by
  simp [slot,next,program];decide

private theorem circuit (k : Nat) : iterateSource next (loop n k) 4=loop n (k+1) := by
  have l : n+1+k*n=(n+k*n)+1 := by omega
  rw [loop,l]
  change iterateSource next (next (slot n 3 (false::true::false::true::copies (n+k*n)))) 3=_
  rw [wrap]
  change slot n 3 ((copies (n+k*n)++[])++copies (n+1))=loop n (k+1)
  rw [List.append_nil,more,loop,Nat.succ_mul,show n+k*n+(n+1)=n+1+(k*n+n) by omega]

theorem recurring (k : Nat) :
    state (program n) (raw a false) (3+4*k)=loop n k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,reached,loop,Nat.zero_mul,Nat.add_zero];rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,state,Focus.Path.plus]
    unfold state at ih
    rw [ih,circuit]

theorem growing (k : Nat) :
    (state (program n) (raw a false) (3+4*k)).tape.length=4*(n+1+k*n) := by
  rw [recurring]
  exact size _

theorem sustained (j : Nat) :
    ¬halted (state (program n) (raw a false) j) ∧
    ¬(target n).marked (state (program n) (raw a false) j) := by
  by_cases h : j<3
  · exact path n a false j h
  obtain ⟨k,r,l,e⟩ : ∃ k r : Nat,r<4 ∧ j=3+4*k+r :=
    ⟨(j-3)/4,(j-3)%4,by omega,by omega⟩
  have f := recurring n a k
  unfold state at f
  rw [e,state,Focus.Path.plus,f,loop,show n+1+k*n=(n+k*n)+1 by omega]
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨(by intro e;cases e),by rintro ⟨_,e⟩;cases e⟩
  all_goals
    simp only [iterateSource,copies,block,List.cons_append,List.nil_append,wrap]
    exact ⟨(by intro e;cases e),by rintro ⟨e,_⟩;cases e⟩

theorem source : Halts next (target n).marked (CTS.initial (program n) (raw a b)) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨i,h⟩ => (sustained n a i).2 h) Bool.false_ne_true
  exact iff_of_true ⟨_,marked n a⟩ rfl

end Rule30.Cable.Latch
