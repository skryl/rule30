import Rule30.ForwardLoomBraidWrites

/-! Attach a moving Braid program to a fixed writer. At the docking
time the continuation to the east is completely unconstrained. Earlier
packet motion need not have behaved like a clock at the eventual site. -/
namespace Rule30.ForwardLoom.Braid.Intake
open Routing.Op (LeftEq)
open Watched.Control
open Seam

def inlet (f : Key) (w : Word) := view (Watched.Control.build (west w) (program f)) 111

variable {X : Row} {f : Key} {a b : Bool} {w : Word}

theorem dock (l : LeftEq (view X 111) (inlet f w))
    (h : Block (view X 111) ⟨a,true,false,b⟩) : Prepared X f a b w := by
  intro i u
  by_cases e : i<111
  · have j := l (i-111) (by omega)
    rw [inlet,view,view,show 111+(i-111)=i by omega] at j
    rw [j]
    exact (restrict (X:=seed f a b w) (p:=west w) (m:=119) (fun _ _ => rfl)
      (by decide : 110≤119) (inputs f a b).1 i (by omega)).symm
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=111+↑k := ⟨(i-111).toNat,by omega⟩
  have j := h k (by omega)
  rw [view,Int.zero_add] at j
  rw [←j,seed,show (111:Int)+↑k=1+↑(110+k:Nat) by omega,right]
  rw [←(inputs f a b).2,Nat.testBit_shiftRight]

theorem behind (l : LeftEq X (inlet f w)) (h : Block X ⟨a,true,false,b⟩) :
    Prepared (view X (-111)) f a b w := by
  have j : view (view X (-111)) 111=X := by
    funext i
    rw [view,view,show -111+(111+i)=i by omega]
  exact dock (by rw [j];exact l) (by rw [j];exact h)

theorem standard (a b : Bool) (c : Code) :
    let q := execute ⟨a,true,false,b⟩ c
    q=⟨q.latch,true,false,q.pin⟩ := by
  induction c generalizing a b with
  | nil => rfl
  | cons k r ih => exact ih _ _

theorem feed (c : Code) (l : LeftEq X (controls (inlet f w) c))
    (h : Block X ⟨a,true,false,b⟩) :
    let q := execute ⟨a,true,false,b⟩ c
    Prepared (view (run X (12*c.length)) (-10*↑c.length-111)) f q.latch q.pin w := by
  obtain ⟨v,g⟩ := continueFrom c l h
  rw [standard a b c] at g
  have e := behind v g
  have k : view (chain X c.length) (-111)=
      view (run X (12*c.length)) (-10*↑c.length-111) := by
    funext i
    rw [view,chain,view,view]
    congr 1;omega
  rw [k] at e
  exact e

def upTime (k : Nat) (c : Code) := 32*k+20+12*c.length
def offset (k : Nat) (c : Code) : Int := -24*↑k-16-10*↑c.length-111

theorem stream (s : Program) (a : Bool) (k : Nat) (g : Key) (v : Bool)
    (c : Code) (f : Key) (w : Word) :
    let x := launch s a k (controls (inlet f w) ((g,v)::c))
    let q := execute ⟨evaluate g a (s k),true,false,v⟩ c
    Prepared (view (run x (upTime k c)) (offset k c)) f q.latch q.pin w := by
  obtain ⟨l,h⟩ := result s a k g v c (inlet f w)
  rw [standard (evaluate g a (s k)) v c] at h
  have e := behind l h
  let x := launch s a k (controls (inlet f w) ((g,v)::c))
  have j : view (view (run x (32*k+20+12*c.length)) (-24*↑k-16-10*↑c.length)) (-111)=
      view (run x (upTime k c)) (offset k c) := by
    funext i
    rw [view,view,view,upTime,offset]
    congr 1;omega
  rw [j] at e
  exact e

end Rule30.ForwardLoom.Braid.Intake
