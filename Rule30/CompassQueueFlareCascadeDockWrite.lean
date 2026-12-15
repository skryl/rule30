import Rule30.CompassQueueFlareCascadeDockCode

/-! Explicit nonempty writes in the second pass on both branches.
All earlier physical ticks are quiet. The zero branch returns to
the productive cycle forever, including after its scheduled test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state plus elapsed)
open ForwardLoom.Switch.Cascade (program target)
open Fast (fetchRaw shape)
open Prefix (alarm)

def lead (b : Bool) := if b then [true,false,false,true] else [true,false,false]
def block (b : Bool) := if b then [true] else [true,false,false]
def before (b : Bool) (j : Nat) := lead b++blocks j
def position (u : Word) (b : Bool) (j : Nat) := depth u+(before b j).length

theorem join (k j : Nat) : blocks k++blocks j=blocks (k+j) := by
  induction k with
  | zero => simp [blocks]
  | succ k ih => simp [blocks,Nat.succ_add,ih]

variable (u : Word) (b : Bool)

theorem rank (j : Nat) : position u b j=depth u+(if b then 4 else 3)+3*j := by
  cases b <;> simp [position,before,lead,length] <;> omega

theorem order (i j : Nat) (h : i<j) : position u b i<position u b j := by
  rw [rank,rank]
  omega

theorem origin (j : Nat) (l : j<weight u) :
    let s := state program (input u b) (position u b j)
    s.tape.head?=some true ∧ program.rules s.phase=block b := by
  have x : nextTape (weight u) b=before b j++blocks (weight u-j) := by
    rw [before,List.append_assoc,join,Nat.add_sub_of_le (by omega)]
    cases b <;> rfl
  dsimp only
  rw [state,position,plus,(consume u b).1,x,iterate]
  obtain ⟨m,d⟩ : ∃ m,weight u-j=m+1 := ⟨weight u-j-1,by omega⟩
  rw [d,blocks,List.cons_append]
  refine ⟨rfl,?_⟩
  have p : (0+(before b j).length)%3=if b then 1 else 0 := by
    cases b <;> simp [before,lead,length] <;> omega
  unfold row program
  dsimp only
  rw [p]
  cases b <;> rfl

theorem prior (h : 2≤weight u) (i : Nat) (l : i<index u) :
    let q := reader u b
    let n := elapsed program (input u b) i
    let s := state program (input u b) i
    let x := run (board u b) (16*n)
    n<count u b ∧ ¬Key.event x ∧ ¬alarm.fires x ∧ ¬q.Mark 3 2 (q.row n) ∧
    q.State s n ∧ q.parse (q.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,q.RawMove [3,1,0] (q.row n) d ↔ d=t) ∧
        n+t=elapsed program (input u b) (i+1) ∧ q.State (next s) (n+t) :=
  Dock.prior (path u b h) (timing u b h) i l

theorem writes (h : 2≤weight u) (j : Nat) (l : j<weight u) :
    let q := reader u b
    let i := position u b j
    let s := state program (input u b) i
    let n := elapsed program (input u b) i
    let x := q.row n
    i<index u ∧ n<count u b ∧ s.tape.head?=some true ∧
      fetchRaw [3,1,0] (q.table 4 x) (3*i)=block b ∧ block b≠[] ∧
      q.parse x (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,q.RawMove [3,1,0] x d ↔ d=t) ∧
        n+t≤count u b ∧ q.State (next s) (n+t) := by
  let i := position u b j
  let n := elapsed program (input u b) i
  let q := reader u b
  have e : i<index u := by
    rw [show i=position u b j from rfl,rank,index]
    split <;> omega
  obtain ⟨a,_,_,_,_,g,t,d,k,f,r⟩ := prior u b h i e
  have x := origin u b j l
  have c : fetchRaw [3,1,0] (q.table 4 (q.row n)) (3*i)=block b := by
    change fetchRaw (shape program) (q.table (shape program).sum (q.row n)) (3*i)=_
    rw [q.rawRead (p:=program) (Dock.raw ..),Fast.fetched]
    have p := (Focus.Path.reaches (p:=program) (w:=input u b) (k:=i)
      (fun z m => (path u b h).live z (by omega))).1
    rw [←p]
    exact x.2
  refine ⟨e,a,x.1,c,by cases b <;> decide,g,t,d,k,?_,r⟩
  rw [f]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt e) with v|v
  · rw [show i+1=index u from v,timing u b h]
    exact Nat.le_refl _
  exact Nat.le_of_lt (prior u b h _ v).1

theorem guarded (h : 2≤weight u) (t : Nat) (l : t<ticks u b) :
    ¬Key.event (run (encoding.row (input u b)) t) ∧
    ¬alarm.fires (run (encoding.row (input u b)) t) := by
  rw [normal u b h]
  exact ⟨fun g => (Nat.ne_of_lt l) ((Dock.event (p:=target) (timing u b h) t).mp g),
    Dock.guarded (p:=target) (timing u b h) t (Nat.le_of_lt l)⟩

theorem continuous (j : Nat) :
    let s := state program (input u false) (depth u+3*j)
    s=initial program (cycle (weight u)) ∧ s.tape.head?=some true ∧
      program.rules s.phase=[true,false,false] := by
  dsimp only
  rw [state,plus,(consume u false).1]
  exact forever (weight u) j

theorem active (i : Nat) : ¬CTS.halted (state program (input u false) i) := by
  intro e
  have d (s : Config program) (z : CTS.halted s) (k : Nat) :
      iterateSource next s k=s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterateSource,show next s=s by rw [next,z],ih]
  have y := (continuous u i).2.1
  change CTS.halted (iterateSource next (initial program (input u false)) i) at e
  rw [state,show depth u+3*i=i+(depth u+2*i) by omega,plus,d _ e,e] at y
  contradiction

theorem foreverMoves (i : Nat) :
    let q := reader u false
    let n := elapsed program (input u false) i
    let s := state program (input u false) i
    q.State s n ∧ q.parse (q.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ v,q.RawMove [3,1,0] (q.row n) v ↔ v=t) ∧
        n+t=elapsed program (input u false) (i+1) ∧ q.State (next s) (n+t) :=
  Focus.Path.move (c:=reader u false) (p:=program) (Dock.raw ..) rfl
    (fun j _ => active u j)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
