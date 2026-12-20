import Rule30.LampStopBorrowTripleOutlet

/-!
The three-decrement alarm has a common period-36 western exterior.
Zero extension at the most significant end chooses the phase. It
changes no input value and adds at most two bit positions.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Diagonal (Tape)
open Diagonal.Packets (recover)
open Drum (stage)
open Script (Job)

theorem Follows.sync {u : Tape} {s : Nat} (h : Follows u 0 s) :
    recover u (18*s)=stage 0 := by
  have a (n : Nat) (l : n≤s) : Follows (recover u (18*n)) 0 (s-n) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro t p
      rw [show 18*(n+1)=18*n+18 by omega,Drum.shifts]
      exact Drum.absorb (s:=s-(n+1)) (fun i f => ih (by omega) i (by omega)) t p
  funext t
  exact a s (by omega) t (by omega)

theorem Follows.recover_equal {u : Tape} {s : Nat} (h : Follows u 2 s)
    (k : Nat) (l : 16+18*s≤k) : recover u k=recover (stage 2) k := by
  have a : Follows (recover u 16) 0 s := by
    intro t p
    rw [Drum.agree h 16 t p,←Drum.recover_stage 2,←Drum.shifts,Drum.recover_stage]
    exact congrFun (Drum.period 0) t
  have b : Follows (recover (stage 2) 16) 0 s := by
    intro t _
    rw [←Drum.recover_stage 2,←Drum.shifts,Drum.recover_stage]
    exact congrFun (Drum.period 0) t
  rw [show k=16+18*s+(k-(16+18*s)) by omega,Drum.shifts,Drum.shifts (stage 2) (16+18*s),
    Drum.shifts u 16,Drum.shifts (stage 2) 16,a.sync,b.sync]

theorem Follows.outside {u : Tape} {s : Nat} (h : Follows u 2 s)
    (j i : Int) (l : i<j-2*↑(16+18*s:Nat)) :
    Drum.western j u i=Drum.western j (stage 2) i := by
  let k := (j-1-i).toNat/2
  have e := Drum.pair j u k
  rw [h.recover_equal k (by unfold k;omega),←Drum.pair j (stage 2) k,Prod.mk.injEq] at e
  by_cases b : i=j-1-2*k
  · rw [b];exact e.2
  rw [show i=j-2-2*k by unfold k at *;omega];exact e.1

theorem period (j i : Int) (l : i<j) :
    Drum.western j (stage 2) (i-36)=Drum.western j (stage 2) i := by
  let k := (j-1-i).toNat/2
  have e := Drum.pair j (stage 2) (k+18)
  have f : recover (stage 2) 18=stage 2 := by
    rw [←Drum.recover_stage 2,←Drum.shifts,Drum.recover_stage,Drum.period,Drum.recover_stage]
  rw [Nat.add_comm k,Drum.shifts,f,←Drum.pair j (stage 2) k,Prod.mk.injEq] at e
  by_cases b : i=j-1-2*k
  · rw [show i-36=j-1-2*↑(18+k:Nat) by omega,b];exact e.2
  rw [show i-36=j-2-2*↑(18+k:Nat) by omega,show i=j-2-2*k by unfold k at *;omega]
  exact e.1

def align (w : List Bool) := w ++ List.replicate (2-w.length%3) false

theorem padding (w : List Bool) :
    number (align w)=number w ∧ (align w).length≤w.length+2 ∧ (align w).length%3=2 := by
  have a (n : Nat) : number (List.replicate n false)=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,number,ih];rfl
  have b (z : List Bool) (n : Nat) : number (z++List.replicate n false)=number z := by
    induction z with
    | nil => exact a n
    | cons q z ih => rw [List.cons_append,number,ih,number]
  rw [align,List.length_append,List.length_replicate,b]
  omega

def horizon (w : List Bool) (v : List Job) := Drum.epoch v+8+(lead (align w)).length

theorem common (w : List Bool) (v : List Job) :
    Follows (input (align w) (Drum.play v)) 2 (horizon w v) := by
  have e : Follows (Drum.play v) 0 (Drum.epoch v) := fun _ p => dif_neg (by omega)
  have a := follows_join (e.weave Mode.third.pad) (lead (align w))
  intro t h
  rw [input,a _ h]
  have l := (padding w).2.2
  have n : Mode.third.pad.length=8 := rfl
  simp only [stage,n,lead_length];congr 1;omega

end Rule30.LampStop.Borrow.Triple
