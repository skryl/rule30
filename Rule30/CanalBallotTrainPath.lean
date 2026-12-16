import Rule30.CanalBallotTrainFacts
import Rule30.CanalBallotTrainSeed

/-! An invariant on a 72-site eastern prefix. The two front readings
are given two stations ahead, where the alarm will be observed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train

open Screen (Seen Keep)
open Packet
open Plan.Packed (join)
variable {x : Row} {y : Nat → Row} {s t r n k w z : Nat} {b : Int}
set_option Elab.async false

def Ready (x : Row) (b : Int) := Seen x b 11 72 word

theorem slide (h : Seen x b t n z)
    (v : ∀i : Fin 41,w.testBit i.val=ground t (40-i.val))
    (l : (t+1)%13=r%13) :
    Seen x (b-41) r (41+n) (join 1 41 w z) := by
  have a : Has x (b-41+1) 41 w := by
    intro i q
    rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,h.1]
    exact v ⟨i,q⟩
  have g := h.2
  rw [show b+1=b-41+1+↑(41:Nat) by omega] at g
  exact ⟨h.1.west.phase (by omega),a.append g⟩

theorem Ready.pulse (h : Ready x b) : Pulse x b := by
  have m : ∀i : Fin 16,(0xadb:Nat).testBit i.val=word.testBit i.val := by decide +kernel
  exact ⟨h.1,fun i e => (m ⟨i,e⟩).trans (h.2 i (by omega))⟩

theorem segment (p : Ready (y s) b) (f : Keep y s 129 (b+72)) :
    Seen (y (s+100)) (b-82) 74 126 west100 ∧
    Seen (y (s+123)) (b-82) 97 113 west123 ∧
    Ready (y (s+129)) (b-41) := by
  have h := slide (r:=12) (w:=0xb43a3761b3) (z:=word) p (by decide +kernel) (by decide)
  have k : Keep y s 100 (b-41+↑beginBand.width) :=
    f.cut (r:=0) (by decide) (by change b-41+113≤_;omega)
  have g := (Screen.transmit k h.1 (d:=beginBand) ⟨23,by decide,h.2⟩ packet).2
  have a : nextBand.holds (y (s+100)) (b-41) := ⟨28,by decide,g.2⟩
  have q (i : Nat) (l : i≤29) :
      Keep y (s+100) i (b-41+↑nextBand.width) :=
    f.cut (by omega) (by change b-41+85≤_;omega)
  have u := (Screen.transmit (q 23 (by decide)) g.1 a copy).2
  have v := (Screen.transmit (q 29 (by decide)) g.1 a returnWord).2
  have m := slide (r:=74) (w:=0x13f683f2b4d) g (by decide +kernel) (by decide)
  have j := slide (r:=97) (w:=0xde7ede719c) u (by decide +kernel) (by decide)
  rw [show b-41-41=b-82 by omega] at j m
  rw [Nat.add_assoc] at j v
  exact ⟨m,j,v.1.phase (by decide),v.2⟩

theorem recur (p : Ready (y s) b)
    (f : ∀i : Nat, Keep y (s+129*i) 129 (b-41*↑i+72)) (k : Nat) :
    Ready (y (s+129*k)) (b-41*↑k) := by
  induction k with
  | zero => simpa using p
  | succ k ih =>
    rw [show s+129*(k+1)=s+129*k+129 by omega,show b-41*↑(k+1:Nat)=b-41*↑k-41 by omega]
    exact (segment ih (f k)).2.2

theorem regular (h : ∀j≤b+469,x j=Gate.board b false true j) (k : Nat) :
    Ready (run x (479+129*k)) (b-82-41*↑k) :=
  recur (y:=run x) (s:=479) (start h) (fun _ => Screen.ordinary _ _ _ _) k

theorem regenerate (h : ∀j≤b+469,x j=Gate.board b false true j) (k : Nat) :
    Seen (run x (579+129*k)) (b-164-41*↑k) 74 126 west100 ∧
    Seen (run x (602+129*k)) (b-164-41*↑k) 97 113 west123 := by
  obtain ⟨r,q,_⟩ := segment (y:=run x) (regular h k) (Screen.ordinary _ _ _ _)
  rw [show b-82-41*↑k-82=b-164-41*↑k by omega] at r q
  rw [show 579+129*k=479+129*k+100 by omega,show 602+129*k=479+129*k+123 by omega]
  exact ⟨r,q⟩

theorem stationary (h : ∀j≤Poll.post n+469,x j=Gate.board (Poll.post n) false true j)
    (l : 0<n) :
    Seen (run x (63+1677*n)) 0 74 126 west100 ∧
    Seen (run x (86+1677*n)) 0 97 113 west123 := by
  have g := regenerate h (13*n-4)
  rwa [show Poll.post n-164-41*↑(13*n-4:Nat)=0 by unfold Poll.post;omega,
    show 579+129*(13*n-4)=63+1677*n by omega,
    show 602+129*(13*n-4)=86+1677*n by omega] at g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train
