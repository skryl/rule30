import Rule30.BobbinLoopArchive

/-!
The current row suffices to recover every live sweep boundary.
The most recent Y is local. At the P turn its five cells are read
contiguously, including the contact that controls the alarm.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000
open Orbit (Last At)

def localWord (x : Row) : Word := [x 2554,x 2558,x 2560,x 2555,x 2562]
def recent (x : Row) := if active x=P then marker x else localWord x
def tape (x : Row) (e : Int) := records x (index e) (index e)++(recent x++active x)

variable {x y : Row} {i : Value}

theorem localCopy (g : Round x i false y) (l : i=3 ∨ i=1 ∨ i=0) :
    localWord (moment x)=Y := by
  have a (j : Nat) (u : j<44) : moment x (2533+↑j)=
      (evolve (Ring.packet (Ring.code (items i))) 2).testBit j := by
    have s : 29≤Four.span (Ring.code (items i)) :=
      (by decide +kernel : ∀ q : Nibble,29≤Four.span q) _
    exact ((segment g) _ (by omega)).symm
  change [moment x (2533+↑(21:Nat)),moment x (2533+↑(25:Nat)),
    moment x (2533+↑(27:Nat)),moment x (2533+↑(22:Nat)),moment x (2533+↑(29:Nat))]=Y
  rw [a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)]
  rcases l with h|h|h <;> subst i <;> decide +kernel

theorem newest (g : Round x i false y) (l : i=3 ∨ i=1 ∨ i=0) : recent (moment x)=Y := by
  have a := localCopy g l
  rw [recent]
  obtain ⟨u,v,w,_⟩ := fields g
  rcases l with h|h|h
  · subst i
    rw [if_pos (u rfl)]
    exact (shown g).1
  · rw [v h,if_neg (by decide)]
    exact a
  rw [w h,if_neg (by decide)]
  exact a

theorem clock (k : Nat) : sample k=moment (orbit Tag.base (k+1)) := by
  rw [sample,firstRow,←run_add,
    show 69538+elapsed k=Orbit.stamp (k+1)+2 by unfold elapsed Orbit.stamp period;omega,
    run_add,Orbit.shift,←run_add]
  rfl

theorem pieces (k : Nat) : recent (sample k)=Y ∧ active (sample k)=Orbit.letter (k+1) := by
  rw [clock]
  have g := Tag.baseReady.after (k+1)
  obtain ⟨a,b,c⟩ := Station.cycle 0 ((k+1)/3)
  rcases (show k+1=3*((k+1)/3) ∨ k+1=3*((k+1)/3)+1 ∨
      k+1=3*((k+1)/3)+2 by omega) with h|h|h
  · rw [←h] at a
    rw [a] at g
    rw [show Orbit.letter (k+1)=X by unfold Orbit.letter;rw [if_pos (by omega)]]
    exact ⟨newest g.round (by decide),(fields g.round).2.2.1 rfl⟩
  · rw [←h] at b
    rw [b] at g
    rw [show Orbit.letter (k+1)=P by unfold Orbit.letter;rw [if_neg (by omega),if_pos (by omega)]]
    exact ⟨newest g.round (by decide),(fields g.round).1 rfl⟩
  rw [←h] at c
  rw [c] at g
  rw [show Orbit.letter (k+1)=Z by unfold Orbit.letter;rw [if_neg (by omega),if_neg (by omega)]]
  exact ⟨newest g.round (by decide),(fields g.round).2.1 rfl⟩

theorem entire (k : Nat) {e : Int} (h : Last (sample k) e) :
    At (input 0 false) (tick 0 k) 4 (tape (sample k) e) := by
  obtain ⟨a,b⟩ := pieces k
  have u := population (x:=sample k) (k:=k) (fun _ q => recovered q) (Nat.le_refl _)
  rw [h.unique (measured k),tape,count,u,a,b,←List.append_assoc,←copies.back]
  have z := live 0 k
  rw [show Orbit.size (0+1) (k+1)=(k+1)/3+1 by unfold Orbit.size;omega] at z
  exact z

theorem readBridge (k : Nat) (a b : Bool) :
    let z := bridge (home k) a b
    Last z (endSite (3*k)) ∧ tape z (endSite (3*k))=test k b := by
  have h := (holds k).round
  let z := bridge (home k) a b
  have q (j : Int) (l : 70000<j) : z j=sample (3*k) j := by
    have e : sample (3*k)=moment (home k) := clock _
    rw [e,←normal h]
    unfold z bridge
    rw [choose,Hub.replace,if_neg (by omega)]
    cases a
    · rfl
    apply Eq.symm
    exact Decidable.byContradiction fun r => by have := (fanout h j).mp r;omega
  obtain ⟨last,r⟩ := older q
  obtain ⟨u,v⟩ := patched h a b
  refine ⟨last,?_⟩
  change tape z _=_
  change active z=P at v
  change marker z=tag b at u
  rw [tape,count,r,recent,v,if_pos rfl,u,show (3*k+1)/3=k by omega]
  rfl

end Rule30.ForwardLoom.Bobbin.Loop
