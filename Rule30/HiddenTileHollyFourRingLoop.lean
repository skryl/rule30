import Rule30.HiddenTileHollyFourRingPins

/-! A repeated head test recirculates actual writes. All inputs use
the same initial west. An isolated flip can interrupt the cycle
arbitrarily late without modifying any further command. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Ring
open Recurrent (frame frame_zero frame_add)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Routing.Op (LeftEq)
open Birch (Exterior)

def build : Nat → Row
  | 0 => fun _ => false
  | k+1 => setup false (build k)
def tape : Row := fun j => if j<0 then build ((-j).toNat/2052+1) j else false
def Live (x : Row) (i : Nibble) := Stored x tape i
def visit (x : Row) (k : Nat) := frame x (108*k)
def queue (i : Nibble) : Nat → Nibble
  | 0 => i
  | k+1 => turn false (queue i k)

variable {x y : Row} {i : Nibble} {j : Int}

theorem same (l : j<0) (h : ∀a,j+2052≤a → a<0 → x a=y a) :
    setup false x j=setup false y j := by
  have p : guard 431285=true := by have h:=advanceSafe;simpa [advance] using h
  rw [setup,setup,carry,carry]
  apply batchSame _ (by simp [p]) l
  rw [List.length_replicate]
  intro a b c
  rw [finish,finish,carry,carry]
  apply batchSame _ (by simp [p]) c
  rw [List.length_replicate]
  intro k u v
  change a+19*↑(9:Nat)≤k at u
  rw [circuit,circuit]
  apply batchSame _ safe.1 v
  intro r s t
  change k+19*↑(47:Nat)≤r at s
  apply batchSame _ safe.2 t
  intro m n q
  change r+19*↑(36:Nat)≤m at n
  exact h _ (by omega) q

theorem stable (a b : Nat) (j : Int)
    (l : j<0) (u : -j≤2052*↑a) (v : -j≤2052*↑b) :
    build a j=build b j := by
  induction a generalizing b j with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [build,build]
      exact same l (fun _ _ q => ih _ _ q (by omega) (by omega))

theorem installed : LeftEq tape (setup false tape) := by
  intro i hi
  rw [tape,if_pos hi,build]
  apply same hi
  intro k l q
  rw [tape,if_pos q]
  exact stable _ _ _ q (by omega) (by omega)

theorem initial (i : Nibble) : Live (loadAt (code i) tape) i := loaded _ _

theorem Live.round (g : Live x i) : Stored x (setup false tape) i :=
  ⟨g.base.trans installed,g.word⟩

theorem Live.after (g : Live x i) (k : Nat) :
    Live (visit x k) (queue i k) := by
  induction k with
  | zero => rw [visit,Nat.mul_zero,frame_zero];exact g
  | succ k ih =>
    rw [visit,Nat.mul_succ,frame_add,queue]
    have a := transfer (op:=false) (i:=queue i k) (x:=visit x k) (y:=tape) ih.round
    rw [show cost false=108 by decide] at a
    exact a

theorem Live.readback (g : Live x i) (k : Nat) :
    atHead (visit x (k+4))=atD (visit x (k+1)) := by
  rw [(exposed (g.after (k+4)).round).1,youngest (g.after (k+1))]
  rw [queue,(slots _ _).1,queue,(slots _ _).2.1,queue,(slots _ _).2.2.1]

theorem Live.periodic (g : Live x i) (k : Nat) :
    right x 1404 (-2053-↑k)=right x 0 (-2053-↑k+2052) := by
  have u := (g.after 1).base (-1-↑k) (by omega)
  have v := g.base (-1-↑k) (by omega)
  unfold visit frame at u
  rw [show (13:Nat)*(108*1)=1404 by decide] at u
  rw [right,right]
  rw [show (-2053:Int)-↑k+↑(1404:Nat)= -1-↑k-6*↑(108*1:Nat) by omega,
    show (-2053:Int)-↑k+2052+↑(0:Nat)= -1-↑k by omega]
  exact u.trans v.symm

theorem exterior : ∃a p,0<p ∧ Exterior tape a p := by
  have h (j : Int) (l : j≤ -2053) :
      right (loadAt (code 0) tape) 1404 j=right (loadAt (code 0) tape) 0 (j+↑(2052:Nat)) := by
    rw [show j= -2053-↑(-2053-j).toNat by omega]
    exact (initial 0).periodic _
  have r := determines (d:=2052) (t:=1404) (s:=0) (by decide) (by decide) h
  obtain ⟨a,p,l,_,w⟩ := r.repeats
  refine ⟨2052+a,p,l,?_⟩
  intro k
  rw [show (-1:Int)-↑(2052+a+k+p)= -1-↑(2052+a+k)-↑p by omega]
  have z := w (-1-↑(2052+a+k)) (by omega)
  rwa [loadAt,loadAt,if_pos (by omega),if_pos (by omega)] at z

theorem cycle (k : Nat) : queue 4 (3*k)=4 ∧ queue 4 (3*k+1)=9 ∧ queue 4 (3*k+2)=2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ,queue,queue,queue]
    simp only [queue,ih.1]
    decide

theorem silence (k : Nat) : queue 0 k=0 := by
  induction k with
  | zero => rfl
  | succ k h => rw [queue,h];rfl

theorem Live.broken (g : Live x 4) (k t : Nat) :
    Live (visit (switch (visit x (3*k))) (2+t)) 0 := by
  have s := g.after (3*k)
  rw [(cycle k).1] at s
  have a := switched (i:=4) (x:=visit x (3*k)) (op:=false) (y:=tape) s.round
  rw [show cost false=108 by decide,show turn false (change 4)=8 by decide] at a
  have l : Live (frame (switch (visit x (3*k))) 108) 8 := a
  have p := transfer (i:=8) (x:=frame (switch (visit x (3*k))) 108)
    (op:=false) (y:=tape) l.round
  rw [show cost false=108 by decide,show turn false 8=0 by decide] at p
  have b : Live (visit (switch (visit x (3*k))) 2) 0 := by
    rw [visit,show 108*2=108+108 by decide,frame_add]
    exact p
  have u := b.after t
  rw [silence] at u
  rw [visit,Nat.mul_add,frame_add]
  exact u

end Rule30.HiddenTile.Holly.Home.Four.Ring
