import Rule30.FlareInterceptMeet

/-! The table (ε, 01) preserves every positive power of 01.
Adding one trailing zero moves the generated pairs to the other
phase and consumes them without any further appends. -/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

abbrev Word := List Bool
def table : CTS.Program :=
  ⟨2,by decide,fun p => if p.val=0 then [] else [false,true]⟩
abbrev Cfg := CTS.Config table
def pairs (m : Nat) := Mill.blocks [false,true] m
def extra (v : Bool) : Word := if v then [false] else []
def input (m : Nat) (v : Bool) := pairs m ++ extra v
def beginAt (w : Word) := CTS.initial table w
def other (w : Word) : Cfg := ⟨⟨1,by decide⟩,w⟩
def state (m : Nat) (v : Bool) (j : Nat) :=
  iterateSource CTS.next (beginAt (input m v)) j

theorem join (m k : Nat) : pairs m ++ pairs k=pairs (m+k) := Mill.join ..
theorem size (m : Nat) : (pairs m).length=2*m := Mill.blockLength ..
theorem pair (m : Nat) : pairs (m+1)=false::true::pairs m := rfl

theorem add (c : Cfg) (j k : Nat) :
    iterateSource CTS.next c (j+k)=iterateSource CTS.next (iterateSource CTS.next c j) k := by
  induction j generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ j ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem next (m : Nat) (v : Bool) (j : Nat) :
    state m v (j+1)=CTS.next (state m v j) := by
  rw [state,add];rfl

theorem rotate (w : Word) (b : Bool) :
    CTS.next (other (b::w))=beginAt (if b then w ++ pairs 1 else w) := by
  cases b <;> simp [other,beginAt,CTS.next,CTS.initial,table,show pairs 1=[false,true] by rfl] <;> rfl

variable {m i : Nat} (v : Bool)

theorem rising (h : i≤m) :
    state m v (2*i)=beginAt (pairs (m-i) ++ (extra v ++ pairs i)) := by
  induction i with
  | zero =>
    rw [show pairs 0=[] by rfl,List.append_nil,Nat.sub_zero]
    rfl
  | succ i ih =>
    rw [show 2*(i+1)=2*i+1+1 by omega,next,next,ih (by omega),
      show m-i=m-(i+1)+1 by omega,pair]
    let w := pairs (m-(i+1)) ++ (extra v ++ pairs i)
    change CTS.next (other (true::w))=_
    rw [rotate,if_pos rfl]
    rw [show w ++ pairs 1=pairs (m-(i+1)) ++ (extra v ++ pairs (i+1)) by
      unfold w;rw [List.append_assoc,List.append_assoc,join]]

theorem risingOdd (h : i<m) :
    state m v (2*i+1)=other (true::(pairs (m-(i+1)) ++ (extra v ++ pairs i))) := by
  rw [next,rising v (by omega),show m-i=m-(i+1)+1 by omega,pair]
  rfl

theorem generated (m : Nat) : state m true (turn m)=other (pairs m) := by
  rw [turn,next,rising true (by omega),Nat.sub_self]
  rfl

theorem falling (h : i≤m) :
    state m true (turn m+2*i)=other (pairs (m-i)) := by
  induction i with
  | zero => simpa using generated m
  | succ i ih =>
    rw [show turn m+2*(i+1)=turn m+2*i+1+1 by omega,next,next,ih (by omega),
      show m-i=m-(i+1)+1 by omega,pair]
    rw [rotate,if_neg (by decide)]
    change other (pairs (m-(i+1)) ++ [])=_
    rw [List.append_nil]

theorem fallingOdd (h : i<m) :
    state m true (turn m+2*i+1)=beginAt (true::pairs (m-(i+1))) := by
  rw [next,falling (by omega),show m-i=m-(i+1)+1 by omega,pair,rotate,if_neg (by decide)]

theorem endState (m : Nat) : state m true (slot m)=other [] := by
  rw [show slot m=turn m+2*m by unfold slot turn;omega,falling (by omega),Nat.sub_self]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
