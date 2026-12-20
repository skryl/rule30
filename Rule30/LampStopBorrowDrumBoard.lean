import Rule30.LampStopBorrowDrum

/-!
A left-moving input diagonal, arbitrary through the chosen finite word,
then the repeating pair stream 00, 00, 11 in a fixed absolute time phase.
Only finitely many sites of the fixed period-36 western stock change.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt realize recover read_realize)
open HiddenTile.Relay (put)

def stream (v : List Digit) : Tape := fun t => if h : t<v.length then v[t] else pulse t

def western (j : Int) (u : Tape) : Row := fun i => realize u (i-(j-1))

def scene (j : Int) (x : Row) (g : Bool) (v : List Digit) : Row := fun i =>
  if i<j then western j (stream v) i else
  if i=j then false else if i=j+1 then g else x i

theorem follows (v : List Digit) (t : Nat) (l : v.length≤t) :
    stream v t=pulse t := dif_neg (by omega)

private theorem shift (x : Row) (t : Nat) (r i : Int) :
    run (fun a => x (a-r)) t i=run x t (i-r) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1-r=i-r-1 by omega,show i+1-r=i-r+1 by omega]

theorem west_read (j : Int) (u : Tape) (t : Nat) :
    readAt (western j u) (j-1) t=u t := by
  have h : readAt (western j u) (j-1) t=readAt (realize u) 0 t := by
    unfold western
    rw [readAt,readAt,shift,shift]
    congr 2 <;> omega
  rw [h]
  exact read_realize u 0 t

theorem read (j : Int) (x : Row) (g : Bool) (v : List Digit) (t : Nat) :
    readAt (scene j x g v) (j-1) t=stream v t := by
  have e (i : Int) (l : i+t<j) :
      run (scene j x g v) t i=run (western j (stream v)) t i := by
    apply light_cone
    intro a _ r
    rw [scene,if_pos (by omega)]
  rw [←west_read j (stream v),readAt,readAt,e _ (by omega),e _ (by omega)]

theorem port (j : Int) (x : Row) (g : Bool) (v : List Digit) :
    Port (scene j x g v) j g v := by
  constructor
  · intro t l
    rw [Nat.zero_add,read,stream,dif_pos l]
  simp [scene,readAt,run,show ¬j+1<j by omega,show j+1≠j by omega]

theorem replace (j : Int) (x : Row) (g : Bool) (v : List Digit) (b : Bool) :
    put (scene j x g v) (j+1) b=scene j x b v := by
  funext i
  by_cases h : i=j+1
  · subst i;simp [scene,put,show ¬j+1<j by omega,show j+1≠j by omega]
  simp [scene,put,h]

theorem east (j : Int) (x : Row) (g : Bool) (v : List Digit)
    (i : Int) (l : j+1<i) : scene j x g v i=x i := by
  rw [scene,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem pair (j : Int) (u : Tape) (k : Nat) :
    (western j u (j-2-2*k),western j u (j-1-2*k))=recover u k 0 := by
  have f : readAt (western j u) (j-1)=u := funext (west_read j u)
  have e := Diagonal.Packets.recover_read (western j u) (j-1) k
  rw [f] at e
  rw [e,readAt,run,Int.natCast_zero,Int.sub_zero,
    show j-1-2*k-1=j-2-2*k by omega]

theorem recurring {u : Tape} {s : Nat} (h : ∀t,s≤t → u t=pulse t)
    (k : Nat) (l : depth s≤k) : recover u k=stage (k-4) := by
  have e (m : Nat) (r : Nat) : stage (r+18*m)=stage r := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show r+18*(m+1)=r+18*m+18 by omega,period,ih]
  have f : k=depth s+(k-depth s) := by omega
  conv => lhs;rw [f,shifts,converge h,recover_stage]
  rw [show k-4=k-depth s+18*s by unfold depth at *;omega,e]

theorem far (j : Int) (x : Row) (g : Bool) (v : List Digit)
    (i : Int) (l : i<j-2*↑(depth v.length)) : scene j x g v i=western j pulse i := by
  let k := (j-1-i).toNat/2
  have q : depth v.length≤k := by unfold k;omega
  have r : depth 0≤k := by unfold depth at *;omega
  have e := pair j (stream v) k
  rw [recurring (follows v) k q,←recurring (u:=pulse) (s:=0) (fun _ _ => rfl) k r,
    ←pair j pulse k,Prod.mk.injEq] at e
  rw [scene,if_pos (by omega)]
  by_cases b : i=j-1-2*k
  · rw [b];exact e.2
  rw [show i=j-2-2*k by unfold k at *;omega]
  exact e.1

theorem repeat_west (j i : Int) (l : i<j-8) :
    western j pulse (i-36)=western j pulse i := by
  let k := (j-1-i).toNat/2
  have r : depth 0≤k := by unfold depth k;omega
  have e := pair j pulse (k+18)
  rw [recurring (s:=0) (fun _ _ => rfl) _ (by omega),
    show k+18-4=k-4+18 by unfold depth at *;omega,period,
    ←recurring (u:=pulse) (s:=0) (fun _ _ => rfl) k r,←pair j pulse k,Prod.mk.injEq] at e
  by_cases b : i=j-1-2*k
  · rw [show i-36=j-1-2*↑(k+18:Nat) by omega,b];exact e.2
  have c : i=j-2-2*k := by unfold k at *;omega
  rw [show i-36=j-2-2*↑(k+18:Nat) by omega,c]
  exact e.1

end Rule30.LampStop.Borrow.Drum
