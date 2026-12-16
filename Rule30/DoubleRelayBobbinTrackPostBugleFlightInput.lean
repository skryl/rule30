import Rule30.DoubleRelayBobbinTrackPostBugleFlightTriple

/-! The only free cells needed are the two gate inputs.
Any extra eastern data are allowed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)

def board (k : Nat) (a b : Bool) (east : Row) : Row := fun j =>
  if j<160+↑k then control k (j-(160+↑k))
  else if j=161+↑k then true
  else if j=162+↑k then a
  else if j=164+↑k then b
  else if j<165+↑k then false
  else east (j-(165+↑k))

def initial (k : Nat) (a b : Bool) := board k a b (fun _ => false)

variable {x : Row} {k : Nat} {a b : Bool}

theorem ready (k : Nat) (a b : Bool) (east : Row) : Launch (board k a b east) k a b := by
  constructor
  · intro j l
    rw [Post.source,view,board,if_pos (by omega),show (160:Int)+↑k+j-(160+↑k)=j by omega]
  all_goals
    rw [Post.source,view,board]
    repeat' first | rfl | omega | split

theorem difference (k : Nat) (a b c d : Bool) (z : Row) (j : Int) :
    board k a b z j≠board k c d z j ↔
      (j=162+↑k ∧ a≠c) ∨ (j=164+↑k ∧ b≠d) := by
  rw [board,board]
  repeat' split
  all_goals simp_all <;> omega

theorem activation (l : 0<k) (a b : Bool) (east : Row) (dense : Bool) :
    (∀t,report dense (board k a b east) t ↔
      (a && b)=true ∧ ∃n,t=64360*k+138628*n+482) :=
  located (ready _ _ _ _) l dense

theorem quiet (l : 0<k) (z : (a && b)=false) (east : Row) (dense : Bool) (t : Nat) :
    ¬report dense (board k a b east) t := by
  rw [activation l,z]
  simp

theorem late (l : 0<k) (east : Row) (dense : Bool) (m : Nat) :
    ∃t>m,report dense (board k true true east) t := by
  refine ⟨64360*k+138628*m+482,by omega,?_⟩
  exact (activation l _ _ _ _ _).mpr ⟨rfl,m,rfl⟩

theorem repeatedWest (g : Launch x k a b) (l : 0<k) (j : Int) (u : j<0) :
    run x (64360*k+138628) j=run x (64360*k) j := by
  have q := receipt g l
  have h := (execute q 1).1 (j-160) (by omega)
  have f := q.1 (j-160) (by omega)
  have e : Bugle.tape steady 1=Bugle.tape steady 0 := tailTape steady 1
  rw [e,view,show (160:Int)+(j-160)=j by omega,steadyTime,Nat.mul_one,←run_add] at h
  rw [view,show (160:Int)+(j-160)=j by omega] at f
  exact h.trans f.symm

theorem bounded (g : Launch x k a b) (l : 0<k) : finite x (64360*k+138628) := by
  apply returning (d:=0) (by decide) (by decide)
  intro j u
  rw [Int.natCast_zero,Int.sub_zero]
  exact repeatedWest g l j u

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
