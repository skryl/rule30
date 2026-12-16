import Rule30.ForwardLoomBraidBell110LatchTransition

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
/-! One fixed program, independent of the entire eastern half-line.
The western tape closes on the first lap for either arrival outcome. -/

theorem cycleSame {x y : Row} {i : Int} (l : i<0)
    (h : ∀k,i+10080≤k → k<0 → x k=y k) : cycle x i=cycle y i := by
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
    rw [Fir.view,Fir.view,panel,panel]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro e k m
      rw [view,view]
      apply Twig.opSame safe (by omega)
      intro v w z
      change (-824:Int)+e+↑(14:Nat)≤v at w
      apply Twig.opSame Bell110.safeSend z
      intro n f r0
      change v+↑(26:Nat)≤n at f
      exact h _ (by omega) r0
    rfl
  rfl

def build : Nat → Row
  | 0 => fun _ => false
  | k+1 => cycle (build k)
def deck : Row := fun j => if j<0 then build ((-j).toNat/10080+1) j else false
def board (east : Row) : Row := fun i =>
  if i< -9 then deck (i+9) else if i<0 then decide (i= -1) else east i
def Live (x : Row) (d : Mode) := LeftEq (view x (-9)) deck ∧ LinkState x d

theorem stable (u v : Nat) (j : Int)
    (l : j<0) (a : -j≤10080*↑u) (b : -j≤10080*↑v) :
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

theorem initial (east : Row) : Live (board east) .listen := by
  refine ⟨?_,?_,by simp [board,phase,Bell110.allowed]⟩
  · intro j l
    rw [view,board,if_pos (by omega),show (-9:Int)+j+9=j by omega]
  intro i g
  change (0:Nat).testBit i=board east (-9+(0+↑i))
  rw [board,if_neg (by omega),if_pos (by omega),decide_eq_false (by omega)]
  simp

variable {x : Row} {m : Mode} {b : Bool}

theorem Live.atStation (h : Live x m) : At x m (panel (wire deck)) := ⟨h.1.trans installed,h.2⟩

theorem Live.round (h : Live x (Latch.label b)) : Ramp x b deck := h.atStation

theorem Live.next (h : Live x (Latch.label b)) : Live (run x period) (result b (face x)) :=
  (h.round (b:=b)).next

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

theorem halfLine (east : Row) (i : Int) (l : i≤ -10-10080) :
    right (board east) 10080 i=right (board east) 0 (i+10080) := by
  let j := i+10080+9
  have a := ((initial east).next (b:=false)).1 j (by unfold j;omega)
  have b := (initial east).1 j (by unfold j;omega)
  have z := a.trans b.symm
  rw [view,view,show (-9:Int)+j=i+10080 by unfold j;omega] at z
  rw [right,right,show i+10080+↑(0:Nat)=i+10080 by omega]
  exact z

theorem west :
    ∃a d : Nat,0<d ∧ ∀east,∀i : Int,i≤ -10-↑a → board east (i-d)=board east i := by
  have g := determines (d:=10080) (by decide) (t:=10080) (s:=0) (by decide)
    (halfLine (fun _ => false))
  obtain ⟨a,d,l,_,w⟩ := g.repeats
  refine ⟨10080+a,d,l,?_⟩
  intro east i k
  have z := w i (by omega)
  rw [board,board,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
