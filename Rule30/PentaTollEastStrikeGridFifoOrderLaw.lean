import Rule30.PentaTollEastStrikeGridFifoGrowthRecord

/-! A noncommuting, unaligned two-rule cyclic program. U contributes
two highs in the same parity, V has length three and reverses parity.
Consequently the ORDER of the first generated blocks matters. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 730

abbrev Word := List Bool
def U : Word := [true,false,true,false]
def V : Word := [false,false,false]

def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then U else V⟩
def config (p : Bool) (w : Word) : CTS.Config program :=
  ⟨if p then ⟨1,by decide⟩ else ⟨0,by decide⟩,w⟩

def block (p : Bool) : Word := if p then V else U
def put (p b : Bool) : Word := if b then block p else []

def out : Bool → Word → Word
  | _,[] => []
  | p,a::w => put p a ++ out (!p) w

def turn : Bool → Word → Bool
  | p,[] => p
  | p,_::w => turn (!p) w

inductive Walk : Bool → Word → Word → Bool → Word → Prop where
  | stop (p v) : Walk p v [] p v
  | take {p b v u q w} :
      Walk (!p) (v++put p b) u q w → Walk p (b::v) (b::u) q w

variable {p q r b : Bool} {u v w s t : Word}

theorem one (p b : Bool) (w : Word) :
    CTS.next (config p (b::w))=config (!p) (w++put p b) := by
  cases p <;> cases b <;> simp [config,program,CTS.next,put,block]

theorem compose (a : Walk p u s q v) (c : Walk q v t r w) : Walk p u (s++t) r w := by
  induction a with
  | stop => exact c
  | take _ ih => exact Walk.take (ih c)

theorem turnAppend (p : Bool) (u v : Word) : turn p (u++v)=turn (turn p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,turn,turn,ih]

theorem outAppend (p : Bool) (u v : Word) : out p (u++v)=out p u++out (turn p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,out,out,turn,ih,List.append_assoc]

theorem rotation (p : Bool) (u v : Word) :
    Walk p (u++v) u (turn p u) (v++out p u) := by
  induction u generalizing p v with
  | nil => rw [turn,out,List.nil_append,List.append_nil];exact .stop _ _
  | cons b u ih =>
    rw [List.cons_append,turn,out]
    apply Walk.take
    rw [List.append_assoc,←List.append_assoc v]
    exact ih _ _

theorem sweep (p : Bool) (u : Word) : Walk p u u (turn p u) (out p u) := by
  simpa using rotation p u []

def copies (s : Word) : Nat → Word
  | 0 => []
  | n+1 => s++copies s n

theorem widths (s : Word) (n : Nat) : (copies s n).length=s.length*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem combine (s : Word) (m n : Nat) : copies s (m+n)=copies s m++copies s n := by
  induction m with
  | zero => rw [Nat.zero_add,copies,List.nil_append]
  | succ m ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem powers (n : Nat) : out false (copies U n)=copies U (2*n) ∧
    turn false (copies U n)=false := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [copies,outAppend,turnAppend,show turn false U=false by rfl,
      show out false U=copies U 2 by rfl,ih.1,ih.2,show 2*(n+1)=2+2*n by omega,combine]
    exact ⟨rfl,rfl⟩

theorem grow (n : Nat) : Walk false (copies U n) (copies U n) false (copies U (2*n)) := by
  have f := sweep false (copies U n)
  rwa [(powers n).1,(powers n).2] at f

theorem silent (w : Word) (l : w.any id=false) (p : Bool) : out p w=[] := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    cases a
    · simp only [List.any_cons,id,Bool.false_or] at l
      rw [out,ih l]
      rfl
    simp at l

/-! In the second generation every high lies in an even position. -/
inductive Even : Word → Prop where
  | nil : Even []
  | pair (b : Bool) {w} : Even w → Even (b::false::w)

theorem Even.append (a : Even u) (c : Even v) : Even (u++v) := by
  induction a with
  | nil => exact c
  | pair b _ ih => exact .pair b ih

theorem Even.phase (h : Even u) (p : Bool) : turn p u=p := by
  induction h with
  | nil => rfl
  | pair _ _ ih => rw [turn,turn,Bool.not_not,ih]

theorem Even.output (h : Even u) (p : Bool) :
    out p u=copies (block p) (u.count true) := by
  induction h with
  | nil => rfl
  | pair b _ ih =>
    rw [out,out,Bool.not_not,ih]
    cases b <;> simp [put,copies]

theorem Even.drains (h : Even u) : (out true u).any id=false := by
  rw [h.output]
  generalize u.count true=n
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.any_append,ih];rfl

theorem twice (p b q : Bool) : Even (out q (put p b)) := by
  cases b
  · exact .nil
  cases p <;> cases q <;> simp only [put,block,if_true,if_false,U,V,out,List.nil_append,
    List.cons_append,Bool.not_true,Bool.not_false,Bool.false_eq_true] <;>
    repeat' first | exact .nil | apply Even.pair

theorem second (p : Bool) (w : Word) (q : Bool) : Even (out q (out p w)) := by
  induction w generalizing p q with
  | nil => exact .nil
  | cons a w ih =>
    rw [out,outAppend]
    exact (twice _ _ _).append (ih _ _)

theorem noncommuting : U++V≠V++U := by decide

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
