import Rule30.ForwardLoomBraidBell110EastCycle

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

/-! One fixed program, independent of the entire eastern half-line.
The western tape closes on the first lap for either arrival outcome. -/

theorem cycleSame {x y : Row} {i : Int} (l : i<0)
    (h : ∀k,i+10079≤k → k<0 → x k=y k) : cycle x i=cycle y i := by
  apply Twig.opSame Bell110.safeReceive l
  intro a p q
  apply Twig.opSame safeOut q
  intro b r s
  change i+↑(31:Nat)≤a at p
  change a+↑(28:Nat)≤b at r
  apply Holly.Home.batchSame _ Holly.Home.outgoing s
  intro c t u
  change b+19*↑(25:Nat)≤c at t
  rw [Holly.Home.cold,Holly.Home.cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro d g j
    rw [Fir.view,Fir.view,arm,arm]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro e k m
      rw [view,view]
      apply Twig.opSame safe (by omega)
      intro v w z
      change (-824:Int)+e+↑(13:Nat)≤v at w
      apply Twig.opSame Bell110.safeSend z
      intro n f r0
      change v+↑(26:Nat)≤n at f
      exact h _ (by omega) r0
    rfl
  rfl

def build : Nat → Row
  | 0 => fun _ => false
  | k+1 => cycle (build k)
def deck : Row := fun j => if j<0 then build ((-j).toNat/10079+1) j else false
def board (east : Row) : Row := fun i =>
  if i< -9 then deck (i+9) else if i<0 then decide (i= -1) else east i
def Live (x : Row) (d : Bool) := LeftEq (view x (-9)) deck ∧ Hold x d

theorem stable (u v : Nat) (j : Int)
    (l : j<0) (a : -j≤10079*↑u) (b : -j≤10079*↑v) :
    build u j=build v j := by
  induction u generalizing v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      apply cycleSame l
      intro k p q
      exact ih _ k q (by omega) (by omega)


theorem installed : LeftEq deck (cycle deck) := by
  intro i l
  rw [deck,if_pos l,build]
  apply cycleSame l
  intro k p q
  rw [deck,if_pos q]
  exact stable _ _ _ q (by omega) (by omega)

theorem initial (east : Row) : Live (board east) true := by
  refine ⟨?_,?_,by simp [board]⟩
  · intro j l
    rw [view,board,if_pos (by omega),show (-9:Int)+j+9=j by omega]
  intro i g
  change (0:Nat).testBit i=board east (-9+(0+↑i))
  rw [board,if_neg (by omega),if_pos (by omega),decide_eq_false (by omega)]
  simp

variable {x : Row} {d : Bool}

theorem Live.round (h : Live x d) : Round x d deck := ⟨h.1.trans installed,h.2⟩

theorem Live.next (h : Live x true) : Live (run x period) (!(read (face x))) := h.round.next

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

theorem halfLine (east : Row) (i : Int) (l : i≤ -10-10079) :
    right (board east) 10079 i=right (board east) 0 (i+10079) := by
  let j := i+10079+9
  have a := (initial east).next.1 j (by unfold j;omega)
  have b := (initial east).1 j (by unfold j;omega)
  have z := a.trans b.symm
  rw [view,view,show (-9:Int)+j=i+10079 by unfold j;omega] at z
  rw [right,right,show i+10079+↑(0:Nat)=i+10079 by omega]
  exact z

theorem west :
    ∃a d : Nat,0<d ∧ ∀east,∀i : Int,i≤ -10-↑a → board east (i-d)=board east i := by
  have g := determines (d:=10079) (by decide) (t:=10079) (s:=0) (by decide)
    (halfLine (fun _ => false))
  obtain ⟨a,d,l,_,w⟩ := g.repeats
  refine ⟨10079+a,d,l,?_⟩
  intro east i k
  have z := w i (by omega)
  rw [board,board,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Bell110Dock.East
