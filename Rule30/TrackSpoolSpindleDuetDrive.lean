import Rule30.TrackSpoolSpindleDuetLoop
import Rule30.TrackSpoolSpindleReelEcho

/-!
Two input letters determine the short or long branch of an actual
high-phase write, its accepted X stream, and the subsequent low
write stream. All addresses and all western stock are fixed by the
payload and the clock count. An age-three edit of the east signal
propagates through the same complete branch.
-/
namespace Rule30.TrackSpool.Spindle.Duet
open HiddenTile (Strip)
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Ruler (frame)
open DoubleRelay.Bobbin
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600

def grow (P : Word) := Reel.copy true (fun _ => true) P
def tail (P : Word) := Burst.program true true P++Reel.program true (grow P)
def program (P : Word) (n : Nat) := List.replicate n clock++(gate++tail P)

def board (P : Word) (n : Nat) (a b : Bool) : Row := fun i =>
  if i<0 then
    let k := (-1-i).toNat
    if k<StripPlan.width (program P n) then StripPlan.bits (program P n) k else false
  else if i<16 then (pair a b).testBit i.toNat else false

def after (P : Word) (x : Row) (j : Int) :=
  Reel.ys (frame x (Reel.date (P.length+1))) (Reel.line j (P.length+1)) (P.length+1)

def Drives (P : Word) (x : Row) (j : Int) (v : Bool) :=
  paper x j 8=input v ∧
  Burst.Ytape x j P.length=Burst.capture P v ∧
  Burst.Ztape x j P.length=Burst.result P v ∧
  after P x j=(Track.emit P v).flatMap output

theorem installed (P : Word) (n : Nat) (a b : Bool) :
    let x := board P n a b
    Two x 0 a b ∧ StripPlan.Ready x 0 (program P n) ∧
    ∀i,i< -↑(StripPlan.width (program P n)) ∨ 16≤i → x i=false := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [board,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  · intro i l
    simp only [board]
    rw [if_pos (by omega),show (-1-((0:Int)-1-↑i)).toNat=i by omega,if_pos l]
  intro i l
  simp only [board]
  split
  · rw [if_neg (by omega)]
  rw [if_neg (by omega)]

variable {x : Row} {j : Int} {a b : Bool} {P : Word} {n : Nat}

theorem decode (h : X x j a) (s : StripPlan.Ready x j (tail P)) :
    Drives P x j a := by
  have l : Pass.Letter x j (some a) := h
  have p := Burst.high (keep:=true) l (StripPlan.Ready.take s)
  have r := Reel.high (keep:=true) l s
  have y := (Reel.Loaded.run (u:=grow P) (v:=[]) (by rw [List.append_nil];exact r)).1
  have t : (grow P).length=P.length+1 := by rw [grow,Reel.copy,List.length_cons,Reel.count]
  rw [t] at y
  exact ⟨h.literal,p.1,p.2,y.trans (Reel.copyY ..)⟩

theorem Two.drive (h : Two x j a b) (s : StripPlan.Ready x j (program P n))
    (d : Bool) :
    let v := pulse a b n
    let y := frame x (date n)
    let k := port j n
    let z := edit y k d
    paper y k 8=input a ∧ paper y (k+8) 8=input v ∧
    frame y 3 (k+8)=v ∧ z (k+8)=d ∧ (∀i,i≠k+8 → z i=frame y 3 i) ∧
    Drives P (frame y 15) (k-20) (nand a v) ∧
    Drives P (frame z 12) (k-20) (nand a d) := by
  obtain ⟨l,m⟩ := h.ticks s
  obtain ⟨u,r⟩ := l.merge m
  obtain ⟨p,q,g,t,w⟩ := l.alternate m d
  exact ⟨l.left.literal,l.right.literal,p,q,g,decode u r,decode t w⟩

theorem active (P : Word) (n : Nat) (b : Bool) :
    let x := board P n true b
    let y := frame x (date n)
    let k := port 0 n
    let v := pulse true b n
    let z := edit y k (!v)
    frame y 3 (k+8)=v ∧
    Drives P (frame y 15) (k-20) (!v) ∧
    Drives P (frame z 12) (k-20) v := by
  obtain ⟨h,m,_⟩ := installed P n true b
  obtain ⟨_,_,q,_,_,u,r⟩ := h.drive m (!(pulse true b n))
  simp only [nand,Bool.true_and,Bool.not_not] at u r
  exact ⟨q,u,r⟩

end Rule30.TrackSpool.Spindle.Duet
