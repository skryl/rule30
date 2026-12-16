import Rule30.ForwardLoomBraidBell110Turn
import Rule30.PacketSpatial

/-! A single, ultimately periodic western half-line for every
initial phase and every eastern exterior. Each lap takes 39 ticks
and moves 18 sites west. -/
namespace Rule30.ForwardLoom.Braid.Bell110
open Pulse110 (Phase stored)
open Routing.Op (LeftEq Pins preserve)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def build : Nat → Row
  | 0 => fun _ => false
  | k+1 => instruction (build k)
def deck : Row := fun i => if i<0 then build ((-i).toNat/57+1) i else false
def seed (s : Phase) (e : Row) : Row := fun i =>
  if i<0 then deck i else if i<8 then (stored s.data).testBit i.toNat else e i
def value (s : Phase) : Nat → Phase
  | 0 => s
  | k+1 => lap (value s k)
def site (k : Nat) : Int := -18*↑k
def atTurn (x : Row) (k : Nat) := view (run x (39*k)) (site k)

theorem retain {x y : Row} {k : Nat} (h : Pins x k y) :
    Pins (instruction x) (57+k) (instruction y) := by
  rw [show 57+k=26+(31+k) by omega]
  exact preserve safeSend (preserve safeReceive h)

theorem stable (a d : Nat) (j : Int)
    (l : j<0) (u : -j≤57*↑a) (v : -j≤57*↑d) : build a j=build d j := by
  induction a generalizing d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [build,build]
      have h : Pins (build a) (57*min a d) (build d) :=
        fun i z f => ih _ _ f (by omega) (by omega)
      apply retain h j _ l
      omega

theorem installed : LeftEq deck (instruction deck) := by
  intro j l
  rw [deck,if_pos l,build]
  have h : Pins (build ((-j).toNat/57)) (57*((-j).toNat/57)) deck := by
    intro a u v
    rw [deck,if_pos v]
    exact stable _ _ _ v (by omega) (by omega)
  apply retain h j _ l
  omega

theorem again (x : Row) (k : Nat) : atTurn x (k+1)=next (atTurn x k) := by
  funext i
  rw [atTurn,next,atTurn,view_run,view,view,view,←run_add,site,site]
  congr 1 <;> omega

theorem follow {x : Row} (s : Phase) (k : Nat) (l : LeftEq x deck) (h : Ready x s) :
    LeftEq (atTurn x k) deck ∧ Ready (atTurn x k) (value s k) := by
  induction k with
  | zero =>
    have e : atTurn x 0=x := by funext i;simp [atTurn,site,view,run]
    rw [e]
    exact ⟨l,h⟩
  | succ k ih =>
    rw [again,value]
    exact regenerate (ih.1.trans installed) ih.2

theorem runAll (s : Phase) (e : Row) (k : Nat) :
    LeftEq (atTurn (seed s e) k) deck ∧ Ready (atTurn (seed s e) k) (value s k) := by
  refine follow s k (fun _ g => if_pos g) ?_
  intro i l
  simp [seed,show ¬((i:Int)<0) by omega,show (i:Int)<8 by omega]

theorem returned (s : Phase) (e : Row) (j : Int) (l : j≤ -58) :
    right (seed s e) 39 j=right (seed s e) 0 (j+57) := by
  have u := (runAll s e 1).1 (j+57) (by omega)
  have v := (runAll s e 0).1 (j+57) (by omega)
  rw [atTurn,view,site] at u v
  rw [right,right,show j+↑(39:Nat)= -18*↑(1:Nat)+(j+57) by omega,
    show j+57+↑(0:Nat)= -18*↑(0:Nat)+(j+57) by omega]
  exact u.trans v.symm

theorem west :
    ∃m r : Nat,0<r ∧ m+r≤57+2^78 ∧
      ∀s : Phase,∀e : Row,∀j : Int,j≤ -1-↑m → seed s e (j-r)=seed s e j := by
  have v := determines (d:=57) (by decide) (t:=39) (s:=0) (by decide)
    (returned .high (fun _ => false))
  obtain ⟨a,r,l,u,w⟩ := v.repeats
  refine ⟨57+a,r,l,by omega,?_⟩
  intro s e j k
  have z := w j (by omega)
  rw [seed,seed,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

theorem cycle (s : Phase) (k : Nat) : value s (4*k)=s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4*(k+1)=4*k+1+1+1+1 by omega,value,value,value,value,ih]
    cases s <;> rfl

end Rule30.ForwardLoom.Braid.Bell110
