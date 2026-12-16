import Rule30.HiddenTileHollyNineAtlas

/-! All eight three-bit inputs to one seven-appendant cyclic tag system.
One source step uses three stationary visits. Each cursor has at most
eight live queue words plus the empty tape. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Seven

open Ivy.Fifo (Word line cursor takeOne)
open Atlas (Catalog Fits Book atStep)

def bits (s : String) : Word := s.toList.map (· == '1')
def source : CTS.Program := ⟨7,by decide,fun j => bits ["00","1","00","11","01","10","11"][j.val]!⟩

def entry (j : Fin 7) (i : Phase) : Word := bits ([
  ["000","001","010","011","","100","101","110","111"],
  ["0000","1100","10","0100","","01","1000","11","00"],
  ["0001","11","1","0","","000","01","100","1001"],
  ["001","","100","1","","0000","00","00100",""],
  ["0011","01","0100","11","","","0","000",""],
  ["1","","100","","","","011","00","101"],
  ["0","0110","10","","","0010","","","11"]][j.val]!)[i.val]!

def books : Catalog source := fun j => ⟨entry j,
  (show ∀j : Fin 7,entry j 4=[] by decide) j⟩

def aux : Nat → Op
  | 9 => ⟨true,[0],[0,0,0],by decide⟩
  | 12 => ⟨true,[0,0,0,0],[],by decide⟩
  | 17 => ⟨false,[],[0,0,2],by decide⟩
  | 19 => ⟨false,[0],[2,0],by decide⟩
  | 20 => ⟨false,[0,2],[0],by decide⟩
  | k => opcode k

def a (j : Fin 7) := aux [2,9,17,8,19,12,12][j.val]!
def b (j : Fin 7) := aux [3,2,20,2,12,2,20][j.val]!
def move (j : Fin 7) (i : Phase) := effect (b j) (effect (a j) (effect (opcode 5) i))

def feed : Feed := fun n =>
  let j := cursor source (n/3)
  if n%3=0 then opcode 5 else if n%3=1 then a j else b j

def Loaded (x : Row) (w : Word) := Aligned x feed 0 (Atlas.label books w 0)

set_option maxRecDepth 4500
set_option maxHeartbeats 20000000

theorem catalogClosed : Atlas.Closed books := by
  unfold Atlas.Closed
  decide +kernel

theorem accepted (x y z : Bool) : Fits books [x,y,z] := by
  apply Atlas.closed catalogClosed
  decide +revert +kernel

theorem acceptsEmpty : Fits books [] := Atlas.closed catalogClosed (by decide +kernel)

theorem quiet (j : Fin 7) : cost (a j).pre<5 ∧ cost (b j).pre<5 := by
  decide +revert +kernel

private theorem moves (j : Fin 7) (i : Phase) :
    move j ((books j).index ((books j).word i)) =
      (books (cursor source (j.val+1))).index (takeOne (source.rules j) ((books j).word i)) := by
  decide +revert +kernel

theorem update {w : Word} (h : Fits books w) (n : Nat) :
    move (cursor source n) (Atlas.label books w n)=Atlas.label books w (n+1) := by
  have t := moves (cursor source n) (Atlas.label books w n)
  have e : cursor source ((cursor source n).val+1)=cursor source (n+1) :=
    Fin.ext (Nat.mod_add_mod _ _ _)
  have z : (books (cursor source n)).word (Atlas.label books w n)=line source w n := h n
  rw [e,z] at t
  rw [Atlas.label,Atlas.label,Ivy.Fifo.tick]
  exact t

theorem silent {j : Nat} (l : j%3≠0) : cost (feed j).pre<5 := by
  rw [feed,if_neg l]
  split
  · exact (quiet _).1
  exact (quiet _).2

theorem repeats : Repeats feed 0 21 := by
  refine ⟨by decide,fun j _ => ?_⟩
  have e : cursor source ((j+21)/3)=cursor source (j/3) := by
    apply Fin.ext
    change ((j+21)/3)%7=(j/3)%7
    omega
  rw [feed,feed,e,show (j+21)%3=j%3 by omega]

theorem installAll : ∃e : Encoding,∀w,Loaded (e.row w) w := by
  obtain ⟨r,d,l,_,q⟩ := recurring repeats
  refine ⟨Atlas.encode books (install feed r d l),fun w => ?_⟩
  have u := q (Atlas.initial books w)
  rw [Atlas.initial,reads] at u
  exact u

theorem block (n : Nat) (i : Phase) :
    state feed (3*n) i 3=move (cursor source n) i := by
  have e (k : Nat) (u : k<3) :
      feed (3*n+k)=(if k=0 then opcode 5 else if k=1 then a (cursor source n)
        else b (cursor source n)) := by
    rw [feed,show (3*n+k)/3=n by omega,show (3*n+k)%3=k by omega]
  rw [state,state,state,state,e _ (by decide),e _ (by decide),e _ (by decide)]
  rfl

theorem computed {w : Word} (h : Fits books w) (k : Nat) :
    state feed 0 (Atlas.label books w 0) (3*k)=Atlas.label books w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,block,update h]

end Rule30.HiddenTile.Holly.Home.Nine.Seven
