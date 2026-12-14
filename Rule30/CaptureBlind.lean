import Rule30.CaptureFast

/-!
For a masked boundary the complete receiver at time zero can be
independent of the data. Two arbitrary bits approach from a distance
of twice the requested latency. A single NOR operation at the exposed
site is enough to drive the stationary detector.
-/
namespace Rule30.Capture
open Ruler

theorem masked_pull (a b : Bool) (p : Rail) : pull p (true,a)=pull p (true,b) := by
  have e (i : Nat) : Latched.pairs p (true,a) (i+1)=Latched.pairs p (true,b) (i+1) := by
    induction i with
    | zero => cases a <;> cases b <;> rfl
    | succ i ih => rw [Latched.pairs,ih,←Latched.pairs]
  funext i
  exact congrArg Prod.fst (e i)

def masked (x : Row) (t : Nat) := ∀ j<t, frame x j 0=true

theorem common {x y : Row} {t : Nat} (p : Rail) (h : masked x t) (g : masked y t) :
    rewind x t p=rewind y t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [rewind,rewind,pair,pair,h _ (by omega),g _ (by omega),masked_pull _ (frame y t 1)]
    exact ih _ (fun i lt => h i (by omega)) (fun i lt => g i (by omega))

namespace Blind

def input (n : Nat) (a b : Bool) : Row := fun i =>
  if i=0 then true else if i=2*(n:Int)+1 then a else if i=2*(n:Int)+2 then b else false

theorem low (n : Nat) (a b : Bool) (k : Nat) (i : Int) (hi : 0<i)
    (lt : i+2*k<2*(n:Int)+1) : frame (input n a b) k i=false := by
  induction k generalizing i with
  | zero =>
    rw [origin,input,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  | succ k ih =>
    rw [add]
    generalize e : frame (input n a b) k = x at *
    rw [frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,ih _ hi (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)];rfl

theorem edge (n : Nat) (a b : Bool) (k : Nat) (lt : k≤n) :
    let i := 2*((n:Int)-k)+1
    let x := frame (input n a b) k
    (x i || x (i+1))=(a || b) := by
  induction k with
  | zero =>
    dsimp only
    rw [origin,input,input]
    simp [show 2*((n:Int)-↑(0:Nat))+1=2*(n:Int)+1 by omega,
      show 2*(n:Int)+1≠0 by omega,show 2*(n:Int)+1+1=2*(n:Int)+2 by omega,
      show 2*(n:Int)+2≠0 by omega,show 2*(n:Int)+2≠2*(n:Int)+1 by omega]
  | succ k ih =>
    let x := frame (input n a b) k
    let j := 2*((n:Int)-↑(k+1:Nat))+1
    have z : x j=false := low _ _ _ _ _ (by unfold j;omega) (by unfold j;omega)
    have p : x (j+1)=false := low _ _ _ _ _ (by unfold j;omega) (by unfold j;omega)
    have e := ih (by omega)
    dsimp only at e ⊢
    rw [add]
    change (frame x 1 j || frame x 1 (j+1))=(a || b)
    rw [frame,frame,run,step,step,run,Int.natCast_one,Int.add_sub_cancel,Int.add_sub_cancel,
      z,p,localRule,localRule]
    rw [show 2*((n:Int)-k)+1=j+1+1 by unfold j;omega] at e
    exact (show ∀ c d : Bool, ((false ^^ (false || c)) || (false ^^ (c || d)))=(c || d)
      by decide) _ _ |>.trans e

theorem quiet (n : Nat) (a b : Bool) : masked (input n a b) (n+1) := by
  intro j lt
  induction j with
  | zero => rw [origin,input,if_pos rfl]
  | succ j ih =>
    have p := ih (by omega)
    rw [add,frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,p,
      low _ _ _ _ _ (by omega) (by omega),low _ _ _ _ _ (by omega) (by omega)];rfl

theorem gate (n : Nat) (a b : Bool) :
    frame (input n a b) (n+1) 0= !(a || b) := by
  have t : (frame (input n a b) n 1 || frame (input n a b) n 2)=(a || b) := by
    simpa using edge n a b n (by omega)
  have p := quiet n a b n (by omega)
  rw [add,frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,p,localRule,show (0:Int)+1=1 by decide,show (1:Int)+1=2 by decide,t]
  cases a <;> cases b <;> rfl

def receiver (n : Nat) := program (input n false false) (n+1) true

def row (n : Nat) (a b : Bool) :=
  shift (glue (input n a b) (receiver n)) (-axis (n+1) true)

theorem layout (n : Nat) (a b : Bool) :
    row n a b=install (input n a b) (n+1) true := by
  rw [row,receiver,install,program,program,common _ (quiet n false false) (quiet n a b)]

theorem location (n : Nat) (a b : Bool) :
    let x := row n a b
    let y := row n false false
    let j := axis (n+1) true+2*(n:Int)+1
    x j=a ∧ x (j+1)=b ∧ ∀ i, i≠j → i≠j+1 → x i=y i := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [row,shift,show -axis (n+1) true+(axis (n+1) true+2*(n:Int)+1)=2*(n:Int)+1 by omega,
      glue,if_neg (by omega),input,if_neg (by omega),if_pos rfl]
  · rw [row,shift,show -axis (n+1) true+(axis (n+1) true+2*(n:Int)+1+1)=2*(n:Int)+2 by omega,
      glue,if_neg (by omega),input,if_neg (by omega),if_neg (by omega),if_pos rfl]
  intro i u v
  rw [row,row,shift,shift,glue,glue,input,input]
  simp only [if_neg (by omega : -axis (n+1) true+i≠2*(n:Int)+1),
    if_neg (by omega : -axis (n+1) true+i≠2*(n:Int)+2)]

theorem capture (n : Nat) (a b : Bool) (t : Nat) :
    TritLatch.pulse.fires (run (row n a b) t) ↔
      time (n+1) true≤t ∧ (t-time (n+1) true)%17=0 ∧ a=false ∧ b=false := by
  rw [layout,fires,gate]
  cases a <;> cases b <;> simp

end Blind
end Rule30.Capture
