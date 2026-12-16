import Rule30.TrackChimeGate
import Rule30.TagRelayApexCommand

/-! A local one-bit transport with exactly the same five-cell interface
at both ends. The western continuation is independent of the payload. -/
namespace Rule30.TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Packet (Has)
open Fir (view)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 1200000

def word (b : Bool) := if b then (22:Nat) else 6
def label (b : Bool) : Nibble := if b then 15 else 2
def Port (x y : Row) (b : Bool) := LeftEq x y ∧ Has x 0 5 (word b)
def angled (y : Row) := route reader 1464 (supply (carry 2 y))
def turns := [command 9,command 131]
def supplyRow (y : Row) := Gate.target (angled (Sequence.lay turns y))

variable {x y : Row} {b : Bool} {i : Nibble}

theorem window (g : Port x y b) :
    x 0=false ∧ x 1=true ∧ x 2=true ∧ x 3=false ∧ x 4=b := by
  have h : ∀z : Bool,(word z).testBit 0=false ∧ (word z).testBit 1=true ∧
      (word z).testBit 2=true ∧ (word z).testBit 3=false ∧ (word z).testBit 4=z := by decide
  obtain ⟨r,s,t,u,v⟩ := h b
  exact ⟨(g.2 0 (by decide)).symm.trans r,(g.2 1 (by decide)).symm.trans s,
    (g.2 2 (by decide)).symm.trans t,(g.2 3 (by decide)).symm.trans u,
    (g.2 4 (by decide)).symm.trans v⟩

theorem transmitted (g : Port x y b) : Gate.read x=b := by
  obtain ⟨_,_,p,q,r⟩ := window g
  simp [Gate.read,Eye.logic,p,q,r]

theorem collect (g : Ready x y (label b)) : Port x y b := by
  refine ⟨g.base,?_⟩
  have h : ∀z : Bool,5≤span (label z) ∧ ∀k : Fin 5,
      (word z).testBit k.val=(code (label z)).testBit k.val := by decide
  intro k l
  exact ((h b).2 ⟨k,l⟩).trans (g.word k (Nat.lt_of_lt_of_le l (h b).1))

theorem approach (g : Port x (Gate.target y) b) :
    Ready (view (run x 482) (-160)) y (Gate.branch b) := by
  have e : Has x 0 2 2 := by
    intro k l
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact (window g).1.symm
    exact (window g).2.1.symm
  have a := Gate.contact g.1 e
  rw [transmitted g] at a
  exact a

theorem shift (g : Ready x (angled y) i) :
    Ready (view (run x 18454) 159) y (turn 2 i) := by
  have h := home.arrived (n:=1464) (y:=carry 2 y) g (by decide)
  have c := Holly.Home.Sixteen.Ready.after (k:=2) (y:=y) h
  have e : Holly.Home.Sixteen.orbit
      (view (run x (3782+10*1464)) (↑(1464:Nat)-1291)) 2=view (run x 18454) 159 := by
    funext j
    rw [Holly.Home.Sixteen.orbit,Fir.view_run,←run_add,view,view,view]
    congr 1;omega
  rw [turn_phase]
  rwa [e] at c

theorem same {j : Int} (l : j<0) (h : ∀k : Int,j+64361≤k → k<0 → x k=y k) :
    supplyRow x j=supplyRow y j := by
  apply Direct.agrees (n:=(-j-642).toNat) _ 482 642 Gate.patch Gate.edges _ (by omega) l
  intro r a b
  apply route_same reader 1464 b
  intro t p q
  apply home.cut q
  intro u c d
  apply carry_same 2 d
  intro v f g
  apply Sequence.same turns g
  intro w i k
  have e : reader.width=1661 := rfl
  have z : Sequence.size turns=45424 := rfl
  exact h _ (by omega) k

theorem core (g : Port x (supplyRow y) b) :
    Ready (view (run x 64360) (-1)) y (label b) := by
  have a := approach (y:=angled (Sequence.lay turns y)) g
  have s := Sequence.send (shift (y:=Sequence.lay turns y) a)
  have u : Sequence.eval turns (turn 2 (Gate.branch b))=label b := by cases b <;> decide +kernel
  have f : run (view (run (view (run x 482) (-160)) 18454) 159)
      (Sequence.size turns)=view (run x 64360) (-1) := by
    funext j
    rw [Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,view,view,view]
    congr 1;omega
  rwa [f,u] at s

end Rule30.TrackChime.Courier
