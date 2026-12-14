import Rule30.CompassDriver

/-!
A single moving interface accepts three kinds of instruction. A
delayed comparison has a lower bound on the count. The other two
instructions work on every count.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Motion (Tape Left)
open Ruler
open FiniteDriver (Machine)

inductive Op where
  | step (switch : Bool)
  | nand (input : Bool)
  | query (switch : Bool) (q : Nat)
  deriving DecidableEq

namespace Op

def ticks : Op → Nat
  | .step _ => 820
  | .nand _ => 843
  | .query _ q => finish q

def width : Op → Nat
  | .step _ => 940
  | .nand _ => 990
  | .query _ _ => 988

def target : Op → Nat → Nat
  | .step v => update v
  | .nand a => fun c => (resultBit a c).toNat
  | .query d q => fun c => (answer d q c).toNat

def legal : Op → Nat → Prop
  | .query _ q => fun c => 9*q+3≤c
  | _ => fun _ => True

def load : Op → Tape → Tape
  | .step v => pass v
  | .nand a => contact a
  | .query d q => ask d q

def encode : Op → Machine
  | .step v => Driver.passCode v
  | .nand a => Driver.nandCode a
  | .query d q => Driver.askCode d q

theorem encode_ok (o : Op) (w : Tape) : o.encode.run w=o.load w := by
  cases o
  · exact Driver.pass_ok _ _
  · exact Driver.nand_ok _ _
  · exact Driver.ask_ok _ _ _

theorem delayed (o : Op) : o.encode.delayed := by
  cases o
  · rw [encode,Driver.passCode]
    exact (Machine.delay_pos _ (by decide)).comp _
  · rw [encode,Driver.nandCode]
    exact (Machine.delay_pos _ (by decide)).comp _
  · rw [encode,Driver.askCode]
    exact (Machine.delay_pos _ (by decide)).comp _

end Op

namespace Schedule

def atTime (x : Row) (t r : Nat) := shift (frame x t) (-↑r)

theorem site (x : Row) (t r : Nat) (j : Int) :
    atTime x t r j=run x t (↑t-r+j) := by
  rw [atTime,shift,frame]
  congr 1
  omega

theorem zero (x : Row) : atTime x 0 0=x := by
  funext j
  simp [atTime,origin,shift]

theorem join (x : Row) (t r u v : Nat) :
    atTime x (t+u) (r+v)=atTime (atTime x t r) u v := by
  rw [atTime,atTime,atTime,move,← add]
  funext j
  rw [shift,shift,shift]
  congr 1
  omega

variable {x : Row} {c : Nat} {w : Tape} {o : Op}

theorem one (h : Ready c (o.load w) x) (e : o.legal c) :
    Ready (o.target c) w (atTime x o.ticks o.width) := by
  cases o with
  | step v => exact Ready.grow (v:=v) h
  | nand a =>
    have r : atTime x 843 990=shift (run x 843) (-147) := by
      funext j
      rw [site,shift]
      congr 1
      omega
    rw [Op.ticks,Op.width,r]
    exact Ready.write (a:=a) h
  | query d q =>
    have r : atTime x (finish q) 988=arrive q x := by
      funext j
      rw [arrive_frame,atTime,shift,show j+ -↑(988:Nat)=j-988 by omega]
    rw [Op.ticks,Op.width,r]
    exact Ready.query (d:=d) (q:=q) h e

def ticks : List Op → Nat
  | [] => 0
  | o::u => o.ticks+ticks u

def width : List Op → Nat
  | [] => 0
  | o::u => o.width+width u

def result : List Op → Nat → Nat
  | [], c => c
  | o::u, c => result u (o.target c)

def allowed : List Op → Nat → Prop
  | [], _ => True
  | o::u, c => o.legal c ∧ allowed u (o.target c)

def load : List Op → Tape → Tape
  | [], w => w
  | o::u, w => o.load (load u w)

def encode : List Op → Machine
  | [] => Machine.identity
  | o::u => o.encode.comp (encode u)

theorem encode_ok (u : List Op) (w : Tape) : (encode u).run w=load u w := by
  induction u with
  | nil => rfl
  | cons o u ih => rw [encode,Machine.combine,Op.encode_ok,ih,load]

theorem append (u v : List Op) (w : Tape) :
    load (u++v) w=load u (load v w) := by
  induction u with
  | nil => rfl
  | cons o u ih => rw [List.cons_append,load,ih,load]

theorem execute (u : List Op) (h : Ready c (load u w) x) (e : allowed u c) :
    Ready (result u c) w (atTime x (ticks u) (width u)) := by
  induction u generalizing c x with
  | nil => rw [ticks,width,zero];exact h
  | cons o u ih =>
    rw [ticks,width,join,result]
    exact ih (one (o:=o) h e.1) e.2

theorem boundary (u v : List Op) (h : Ready c (load (u++v) w) x)
    (e : allowed u c) :
    Ready (result u c) (load v w) (atTime x (ticks u) (width u)) := by
  rw [append] at h
  exact execute u h e

def place (w : Tape) (c : Nat) : Row := fun j =>
  if j<0 then w (-1-j).toNat else seed (fun _ => false) c j

theorem ready (w : Tape) (c : Nat) : Ready c w (place w c) := by
  refine ⟨(initial (fun _ => false) c).1.copy (fun i hi => if_neg (by omega)),fun d => ?_⟩
  rw [place,if_pos (by omega),show (-1-(-1-(d:Int))).toNat=d by omega]

theorem blank (w : Tape) (c : Nat) (j : Int) (lo : gap c+31≤j) :
    place w c j=false := by
  have := gap_nonneg c
  rw [place,if_neg (by omega),seed.right _ _ _ lo]

theorem common (w : Tape) (c d : Nat) (j : Int) (lt : j<0) :
    place w c j=place w d j := by rw [place,place,if_pos lt,if_pos lt]

end Schedule
end Rule30.Rotor.Front.Pair.Compass.Port
