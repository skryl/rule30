import Rule30.HiddenFollowPathWords

/-!
Which physical tap crosses the observer? A matching index k skips
entire balanced records. Inside the chosen record the first timing
section saves exactly one bit position for each product. No result
or address is used in constructing the array.
-/
namespace Rule30.HiddenFollow.Phase.Path
open State (low)
open Tally (mark)

theorem limit (u : List (Bool × Bool)) : dot u≤u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons z u ih =>
    obtain ⟨a,b⟩ := z
    rw [dot,List.length_cons]
    have : (a && b).toNat≤1 := by cases a <;> cases b <;> decide
    omega

theorem begin_one (d : Bool) :
    distance (start d)=3225 ∧ elapsed low (start d)+mark (finish low (start d))=2909 ∧
    Tap.value (finish low (start d))=d := by cases d <;> decide +kernel

theorem locate (u : List Bool) (n : Nat) (l : n<u.length) :
    ∃v w,bank u=v++true::w ∧ distance v=8124*n+3225 ∧
      elapsed low v+mark (finish low v)=6118*n+2909 ∧
      Tap.value (finish low v)=u[n] := by
  induction u generalizing n with
  | nil => simp at l
  | cons d u ih =>
    cases n with
    | zero =>
      refine ⟨start d,[false,true,false,false]++bank u,?_,?_⟩
      · rw [bank,literal,List.append_assoc];rfl
      exact begin_one d
    | succ n =>
      obtain ⟨v,w,h,k,e,f⟩ := ih n (by rw [List.length_cons] at l;omega)
      obtain ⟨p,_,g,t⟩ := one_cell d
      refine ⟨literal d++v,w,?_,?_,?_,?_⟩
      · rw [bank,h,List.append_assoc]
      · rw [distance_append,p,k];omega
      · rw [elapsed_append,finish_append,g,t];omega
      rw [finish_append,g,List.getElem_cons_succ]
      exact f

variable {m : Nat}

def Block.column (b : Block m) := dot b.inputs
def Block.answer (b : Block m) :=
  b.cells[b.column]'(by have := limit b.inputs;rw [b.rows] at this;unfold Block.column;rw [b.columns];omega)

theorem split (b : Block m) :
    ∃v w,b.body=v++true::w ∧ distance v=411738*m+8124*b.column+3225 ∧
      elapsed low v+mark (finish low v)=309738*m+8124*b.column+2909 ∧
      Tap.value (finish low v)=b.answer := by
  have l : b.column<b.cells.length := by
    have e := limit b.inputs
    rw [b.rows] at e
    rw [b.columns,Block.column]
    omega
  obtain ⟨v,w,g,h,u,t⟩ := locate b.cells b.column l
  obtain ⟨q,_,e,r⟩ := amount true b.inputs
  rw [if_pos rfl] at q
  rw [if_pos rfl,b.rows] at r
  refine ⟨side true b.inputs ++ v,w++(side false b.inputs ++ record false false),?_,?_,?_,?_⟩
  · simp only [Block.body,g,List.append_assoc,List.cons_append]
  · rw [distance_append,q,b.rows,h];omega
  · rw [elapsed_append,finish_append,e,r]
    unfold Block.column at *
    omega
  rw [finish_append,e]
  exact t

abbrev Rows (m : Nat) := Nat → Block m

def program (b : Rows m) : Nat → List Bool
  | 0 => []
  | n+1 => program b n ++ (b n).body

def slot (m k : Nat) := 300*m+k*stride m
def date (b : Rows m) (k : Nat) :=
  3653+411738*m+k*width m+8124*(b k).column

theorem balanced (b : Rows m) (k : Nat) :
    distance (program b k)=k*width m ∧ (program b k).length=k*count m ∧
    finish low (program b k)=low ∧ elapsed low (program b k)=k*ticks m := by
  induction k with
  | zero => simp [program,distance,finish,elapsed]
  | succ k ih =>
    obtain ⟨d,z,g,t⟩ := complete (b k)
    rw [program,distance_append,List.length_append,finish_append,elapsed_append,
      ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,d,z,g,t,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem difference (m k : Nat) : k*width m=k*ticks m+340*(k*stride m) := by
  rw [show width m=ticks m+340*stride m by unfold width ticks stride;omega,
    Nat.mul_add,Nat.mul_left_comm k 340]

theorem chosen (b : Rows m) (k : Nat) :
    ∃v w,program b (k+1)=v++true::w ∧
      distance v+428=date b k ∧
      744+340*slot m k+elapsed low v+mark (finish low v)=date b k ∧
      Tap.value (finish low v)=(b k).answer := by
  obtain ⟨v,w,h,d,t,e⟩ := split (b k)
  obtain ⟨p,_,r,a⟩ := balanced b k
  refine ⟨program b k++v,w,?_,?_,?_,?_⟩
  · rw [program,h,List.append_assoc]
  · rw [distance_append,p,d,date];omega
  · rw [elapsed_append,finish_append,a,r,slot,date,difference];omega
  rw [finish_append,r]
  exact e

end Rule30.HiddenFollow.Phase.Path
