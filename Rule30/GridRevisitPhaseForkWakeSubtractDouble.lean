import Rule30.GridRevisitPhaseForkWakeSubtractSingle
import Rule30.LampStopBorrowDoubleRead

/-!
One live command can control two adjacent operations on the same
arbitrary-length operand. Three pad choices copy, complement or
separately initialize the second command. In each case the earlier
pairs are identical for both values of the arriving control.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Twice
open HiddenTile (Strip tick)
open Ruler (frame)
open LampStop
open Diagonal.Packets (readAt)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

inductive Mode where
  | copy
  | opposite
  | second (h : Bool)

def pad : Mode → Pad
  | .copy => ⟨5,3,17⟩
  | .opposite => ⟨6,38,17⟩
  | .second h => ⟨14,if h then 5643 else 9323,23⟩
def first : Mode → Bool → Bool
  | .second _,c => !c
  | _,c => c
def second : Mode → Bool → Bool
  | .copy,c => c
  | .opposite,c => !c
  | .second h,_ => h

def index (f : Mode) (a m : Nat) (w : List Bool) := (pad f).index a (12*w.length) m
def source (f : Mode) (a m : Nat) (w : List Bool) (c : Bool) :=
  (pad f).command a (12*w.length) (digits (Borrow.Double.program w)) (index f a m w) c
def date (f : Mode) (a m : Nat) (w : List Bool) := (pad f).date (index f a m w)
def contact (f : Mode) (a m : Nat) (w : List Bool) (c : Bool) :=
  frame (source f a m w c) (date f a m w)
def ray (f : Mode) := (pad f).ray

theorem valid (f : Mode) : (pad f).Valid := by
  unfold Pad.Valid
  match f with
  | .copy => decide +kernel
  | .opposite => decide +kernel
  | .second true => decide +kernel
  | .second false => decide +kernel

def pair (v : Nat) := (v.testBit 0,v.testBit 1)
def stagger (v : Nat) := (pair v,pair (tick v),pair (tick (tick v)))

theorem shape (f : Mode) (c : Bool) :
    let v := (pad f).out c
    stagger v=Borrow.Double.state (first f c) (second f c) ((tick v).testBit 1) := by
  match f with
  | .copy => cases c <;> decide +kernel
  | .opposite => cases c <;> decide +kernel
  | .second h => cases h <;> cases c <;> decide +kernel

private theorem at_pair {x : Row} {j : Int} {n k v : Nat}
    (z : Strip (frame x n) j k v) (l : 2≤k) :
    readAt x (j+1+2*↑n) n=pair v := by
  have h := z 0 (by omega)
  have g := z 1 (by omega)
  simp only [frame,Int.natCast_zero,Int.add_zero,Int.natCast_one] at h g
  rw [readAt,pair,show j+1+2*↑n-↑n-1=j+↑n by omega,
    show j+1+2*↑n-↑n=j+1+↑n by omega,h,g]

theorem line {x : Row} {j : Int} {v : Nat} (z : Strip x j 6 v) :
    Borrow.Double.line x j 0=stagger v := by
  have r : Strip (frame x 0) j 6 v := by rw [Ruler.origin];exact z
  have a := at_pair r (by decide)
  have b := at_pair r.next (by decide)
  have c := at_pair r.next.next (by decide)
  rw [show j+1+2*↑(0:Nat)=j+1 by omega] at a
  rw [show j+1+2*↑(0+1:Nat)=j+3 by omega] at b
  rw [show j+1+2*↑(0+1+1:Nat)=j+5 by omega] at c
  exact Prod.ext a (Prod.ext b c)

theorem ready (f : Mode) (a m : Nat) (w : List Bool) (c : Bool) :
    Borrow.Double.Ready (contact f a m w c) (ray f) 0 (first f c) (second f c) w := by
  obtain ⟨h,z⟩ := (pad f).ready (valid f) a (12*w.length) m (digits (Borrow.Double.program w)) c
  exact ⟨operand z (by simp;omega),_,(line h).trans (shape f c)⟩

theorem adjacent (f : Mode) (a m : Nat) (w : List Bool) (c : Bool) :
    let x := source f a m w c
    let t := date f a m w
    let j := ray f+↑t
    let u := Borrow.result (first f c) w
    let v := Borrow.result (second f c) u
    (∀i (l : i<w.length),
      run x (t+(6*i+3)) (j-↑(6*i:Nat)+1)=u[i]'(by simp [u,l]) ∧
      run x (t+(6*i+3)) (j-↑(6*i:Nat)+2)=v[i]'(by simp [u,v,l])) ∧
    run x (t+6*w.length) (j+1-↑(6*w.length:Nat))=Borrow.last (first f c) w ∧
    run x (t+(6*w.length+2)) (j+3-↑(6*w.length:Nat))=(!Borrow.last (second f c) u) := by
  have h := ready f a m w c
  obtain ⟨b,d⟩ := h.flags
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i l
    obtain ⟨_,_,e,g⟩ := h.read i l
    rw [contact,later] at e g
    exact ⟨by rw [←e];congr 1;omega,by rw [←g];congr 1;omega⟩
  · rw [contact,later] at b
    rw [←b];congr 1;omega
  rw [contact,later] at d
  rw [←d];congr 1;omega

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Twice
