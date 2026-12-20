import Rule30.LampStopBorrowDrumMarker

/-!
After the program, the register repeats a three-tick read-and-write
cycle on a single orbit. Each cycle computes two successive inversions.
The two choices of final state have different duty cycles.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal (Digit Tape send)
open Diagonal.Packets (readAt recover)
open HiddenTile.Relay (put)
open Script (Job ticks code value)

def guard (v : List Job) := 15+(3-ticks v%3)%3
def prefixWord (v : List Job) := code v++List.replicate (guard v) (false,false)
def epoch (v : List Job) := (prefixWord v).length

theorem timing (v : List Job) : epoch v=ticks v+guard v := by
  simp [epoch,prefixWord]

theorem aligned (v : List Job) : epoch v%3=0 := by
  rw [timing];unfold guard;omega

def play (v : List Job) : Tape := fun t =>
  if l : t<epoch v then (prefixWord v)[t]'l else stage 0 t

def row (j : Int) (x : Row) (g : Bool) (v : List Job) : Row := fun i =>
  if i<j then western j (play v) i else
  if i=j then false else if i=j+1 then g else x i

theorem loaded (j : Int) (x : Row) (g : Bool) (v : List Job) (t : Nat) :
    readAt (row j x g v) (j-1) t=play v t := by
  have e (i : Int) (l : i+t<j) :
      run (row j x g v) t i=run (western j (play v)) t i := by
    apply light_cone
    intro a _ r
    rw [row,if_pos (by omega)]
  rw [←west_read j (play v),readAt,readAt,e _ (by omega),e _ (by omega)]

theorem prepared (j : Int) (x : Row) (g : Bool) (v : List Job) :
    Port (row j x g v) j g (prefixWord v) := by
  constructor
  · intro t l
    rw [Nat.zero_add,loaded,play,dif_pos (show t<epoch v from l)]
  simp [row,readAt,run,show ¬j+1<j by omega,show j+1≠j by omega]

theorem initial (j : Int) (x : Row) (g : Bool) (v : List Job) :
    Port (row j x g v) j g (code v) :=
  (prepared j x g v).first

theorem toggle (j : Int) (x : Row) (g : Bool) (v : List Job) (b : Bool) :
    put (row j x g v) (j+1) b=row j x b v := by
  funext i
  by_cases h : i=j+1
  · subst i;simp [row,put,show ¬j+1<j by omega,show j+1≠j by omega]
  simp [row,put,h]

theorem exterior (j : Int) (x : Row) (g : Bool) (v : List Job)
    (i : Int) (l : j+1<i) : row j x g v i=x i := by
  rw [row,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem sync (v : List Job) : recover (play v) (18*epoch v)=stage 0 := by
  have p (n : Nat) (l : n≤epoch v) :
      ∀t,epoch v-n≤t → recover (play v) (18*n) t=stage 0 t := by
    induction n with
    | zero =>
      intro t e
      exact dif_neg (by omega)
    | succ n ih =>
      intro t e
      rw [show 18*(n+1)=18*n+18 by omega,shifts]
      exact absorb (s:=epoch v-(n+1)) (fun i h => ih (by omega) i (by omega)) t e
  funext t
  exact p (epoch v) (by omega) t (by omega)

theorem background (j : Int) (x : Row) (g : Bool) (v : List Job) (i : Int)
    (l : i<j-36*↑(epoch v)) : row j x g v i=western j (stage 0) i := by
  let k := (j-1-i).toNat/2
  have e (r : Nat) : recover (play v) (r+18*epoch v)=stage (r+18*epoch v) := by
    have f (n : Nat) : stage (r+18*n)=stage r := by
      induction n with
      | zero => rfl
      | succ n ih => rw [show r+18*(n+1)=r+18*n+18 by omega,period,ih]
    rw [f,Nat.add_comm,shifts,sync,recover_stage]
  have d : recover (play v) k=stage k := by
    rw [show k=(k-18*epoch v)+18*epoch v by unfold k;omega]
    exact e _
  have f := pair j (play v) k
  rw [d,←recover_stage,←pair j (stage 0) k,Prod.mk.injEq] at f
  rw [row,if_pos (by omega)]
  by_cases b : i=j-1-2*k
  · rw [b];exact f.2
  rw [show i=j-2-2*k by unfold k at *;omega]
  exact f.1

theorem period36 (j i : Int) (l : i<j) :
    western j (stage 0) (i-36)=western j (stage 0) i := by
  let k := (j-1-i).toNat/2
  have e := pair j (stage 0) (k+18)
  rw [recover_stage,period,←recover_stage k,←pair j (stage 0) k,Prod.mk.injEq] at e
  by_cases b : i=j-1-2*k
  · rw [show i-36=j-1-2*↑(k+18:Nat) by omega,b];exact e.2
  have c : i=j-2-2*k := by unfold k at *;omega
  rw [show i-36=j-2-2*↑(k+18:Nat) by omega,c]
  exact e.1

structure Live (x : Row) (j : Int) (t : Nat) (b : Bool) : Prop where
  carry : readAt x (j+1) t=(false,b)
  clock : ∀n,readAt x (j-1) (t+n)=target n

theorem begin (j : Int) (x : Row) (g : Bool) (v : List Job) :
    Live (row j x g v) j (epoch v) (value g v) := by
  have f (n : Nat) (b : Bool) :
      finish (false,b) (List.replicate n (false,false))=(false,b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,finish,show send (false,false) (false,b)=(false,b) by
        cases b <;> rfl,ih]
  constructor
  · have h := prepared j x g v
    rw [epoch,finish_read h.data h.live,prefixWord,Script.finish_append,
      Script.script_finish,f]
  intro n
  have l := aligned v
  rw [loaded,play,dif_neg (by omega),target_eq,target,target,
    show (epoch v+n)%3=n%3 by omega]

variable {x : Row} {j : Int} {t : Nat} {b : Bool}

theorem Live.cycle (h : Live x j t b) :
    readAt x (j+1) (t+1)=(false,!b) ∧ readAt x (j+1) (t+2)=(false,!b) ∧
    Live x j (t+3) b := by
  have a : readAt x (j+1) (t+1)=(false,!b) := by
    rw [localStep,h.carry,(show readAt x (j-1) t=target 0 from h.clock 0)];cases b <;> rfl
  have d : readAt x (j+1) (t+2)=(false,!b) := by
    rw [localStep,a,h.clock 1];cases b <;> rfl
  refine ⟨a,d,?_,?_⟩
  · rw [localStep,d,h.clock 2];cases b <;> rfl
  intro n
  rw [Nat.add_assoc,h.clock,target,target,show (3+n)%3=n%3 by omega]

theorem Live.again (h : Live x j t b) (n : Nat) : Live x j (t+3*n) b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show t+3*(n+1)=t+3*n+3 by omega]
    exact ih.cycle.2.2

end Rule30.LampStop.Borrow.Drum
