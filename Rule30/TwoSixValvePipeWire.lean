import Rule30.TwoSixValvePipe

/-!
A one-bit pulse traverses a line of equality gates. Position j
stores one phase bit and one travelling bit. The input gate uses
six current physical samples at the write frontier. No tick count
enters the transition function.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board)
open Arithmetic (Tape)

abbrev Bits (i : Nat) := Fin i → Bool
def cut (i : Nat) (r : Tape) : Bits i := fun j => r j.val

def agree (i d : Nat) (v : Tape) : Bool :=
  decide (∀ j : Fin 6, v (i+j.val)=Log.target d j.val)

def tick {i : Nat} (r x : Bits i) (v : Tape) (d : Nat) : Bits i :=
  fun j =>
    let prev := if h : j.val=0 then agree i d v else x ⟨j.val-1,by omega⟩
    prev && (v j.val == r j)

def line (s : Board) (r : Tape) (i d b : Nat) : Nat → Bits i
  | 0 => fun _ => false
  | n+1 => tick (cut i r) (line s r i d b n) (input s (b+n)) d

def wire (s : Board) (r : Tape) (i d b j n : Nat) : Bool :=
  if h : j<i then line s r i d b n ⟨j,h⟩ else false

def hit (s : Board) (r : Tape) (i d b n : Nat) :=
  wire s r i d b (i-1) n

variable {s : Board} {r : Tape} {i b d j n : Nat}

theorem start (l : 0<i) :
    wire s r i d b 0 (n+1)=
      (agree i d (input s (b+n)) && (input s (b+n) 0 == r 0)) := by
  simp only [wire,dif_pos l,line,tick,cut,dif_pos]

theorem successor (l : j+1<i) :
    wire s r i d b (j+1) (n+1)=
      (wire s r i d b j n && (input s (b+n) (j+1) == r (j+1))) := by
  simp only [wire,dif_pos l,dif_pos (show j<i by omega),line,tick,cut,
    Nat.add_sub_cancel,dif_neg (Nat.succ_ne_zero j)]

theorem quiet (l : j<i) (u : n≤j) : wire s r i d b j n=false := by
  induction n generalizing j with
  | zero => simp only [wire,dif_pos l,line]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [successor l,ih (by omega) (by omega),Bool.false_and]

theorem travels (l : j<i) (k : Nat) :
    wire s r i d b j (k+j+1)=true ↔
      agree i d (input s (b+k))=true ∧ Locked s r (j+1) (b+k) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,start l,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨a,e⟩
      refine ⟨a,?_⟩
      intro j u
      rw [show j=0 by omega]
      exact e
    exact fun h => ⟨h.1,h.2 0 (by omega)⟩
  | succ j ih =>
    rw [←Nat.add_assoc k,successor l,Bool.and_eq_true,beq_iff_eq,ih (by omega)]
    rw [show b+(k+j+1)=b+k+(j+1) by omega]
    constructor
    · rintro ⟨⟨a,t⟩,e⟩
      refine ⟨a,?_⟩
      intro f u
      by_cases x : f=j+1
      · subst f;exact e
      exact t _ (by omega)
    exact fun h => ⟨⟨h.1,fun j l => h.2 j (by omega)⟩,h.2 _ (by omega)⟩

theorem trial (l : 0<i) (k : Nat) :
    hit s r i d b (k+i)=true ↔
      agree i d (input s (b+k))=true ∧ Locked s r i (b+k) := by
  have h := travels (s:=s) (r:=r) (d:=d) (b:=b) (show i-1<i by omega) k
  rw [Nat.add_assoc,Nat.sub_add_cancel l] at h
  exact h

theorem cold (l : n<i) : hit s r i d b n=false :=
  quiet (by omega) (by omega)

end Rule30.Two.Six.Valve.Pipe
