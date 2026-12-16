import Rule30.QueueDialQuotaReverse

/-! Four physical states maintain the accumulated disjunction and one candidate match. Each nonconstant instruction inspects exactly one literal input bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice slide slideRun)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks)
open Copper.GuardDuet (plate core span)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open HiddenTile.Ivy.Fifo (line takeOne tick)
local notation "program" => TrackSignal.table
set_option maxRecDepth 1400
set_option maxHeartbeats 90000


def bits (a b : Bool) : Fin 4 :=
  ⟨a.toNat+2*b.toNat,by cases a <;> cases b <;> decide⟩
def test (a b : Bool) : Map := fun s => bits (primary s) (Watched.Control.Motion.Duet.second s && (a==b))
def finish (valid : Bool) : Map := fun s => bits (primary s && !(Watched.Control.Motion.Duet.second s && valid)) true

def scan : Word → Word → List Map
  | a::w,b::v => test a b::scan w v
  | [],[] => [finish true]
  | _,_ => [finish false]
def circuit (w : Word) : List Word → List Map
  | [] => []
  | v::vs => scan w v++circuit w vs
def align (fs : List Map) := fs++List.replicate (19-fs.length%11) (id : Map)
def code (P w : Word) (h : Nat) := align (circuit w (targets P h))
def flag (fs : List Map) := !primary (compute fs (bits true true))

theorem fst (a b : Bool) : primary (bits a b)=a := by cases a <;> cases b <;> rfl
theorem snd (a b : Bool) : Watched.Control.Motion.Duet.second (bits a b)=b := by cases a <;> cases b <;> rfl

theorem chain (f g : List Map) (s : Fin 4) : compute (f++g) s=compute g (compute f s) := by
  induction f generalizing s with
  | nil => rfl
  | cons h f ih => rw [List.cons_append,compute,ih,compute]

theorem tested (w v : Word) (a b : Bool) :
    compute (scan w v) (bits a b)=bits (a && !(b && decide (w=v))) true := by
  induction w generalizing v b with
  | nil => cases v <;> simp [scan,compute,finish,fst,snd]
  | cons x w ih =>
    cases v with
    | nil => simp [scan,compute,finish,fst,snd]
    | cons y v =>
      rw [scan,compute,test,fst,snd,ih]
      cases x <;> cases y <;> simp [Bool.and_assoc]

theorem list (w : Word) (vs : List Word) (a : Bool) :
    compute (circuit w vs) (bits a true)=bits (a && !(decide (w∈vs))) true := by
  induction vs generalizing a with
  | nil => simp [circuit,compute]
  | cons v vs ih =>
    rw [circuit,chain,tested,ih]
    simp [Bool.and_assoc]

theorem duration (w v : Word) : (scan w v).length=min w.length v.length+1 := by
  induction w generalizing v with
  | nil => cases v <;> simp [scan]
  | cons a w ih =>
    cases v with
    | nil => simp [scan]
    | cons b v => rw [scan,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem uniform (w v : Word) (l : w.length=v.length) (vs : List Word) :
    (circuit w vs).length=(circuit v vs).length := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [circuit,circuit,List.length_append,List.length_append,duration,duration,l,ih]

theorem multiple (fs : List Map) : (Copper.GuardDuet.span (align fs).length+1)%11=0 := by
  rw [Copper.GuardDuet.span,Watched.Control.Motion.Duet.Sync.ticks,align,List.length_append,List.length_replicate]
  omega

theorem pass (fs : List Map) : flag (align fs)=flag fs := by
  have a (n : Nat) (s : Fin 4) : compute (List.replicate n (id : Map)) s=s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,compute];exact ih
  rw [flag,align,chain,a];rfl

theorem accepts (P w : Word) (h : Nat) :
    flag (code P w h)=true ↔ ∃j,j≤h ∧ HiddenTile.Ivy.Fifo.line (program P) w j=ten := by
  rw [code,pass,flag,list,fst,←catalog]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
