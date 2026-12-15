import Rule30.ForwardLoomForgeDriveEdit

/-! Receive each pair, then pass the occupied bit to the second gate.
The inlet is 51 cells west of the outlet. No timer is used in either
local predicate. -/
namespace Rule30.ForwardLoom.Forge.Drive

def west (x : Row) : Row := fun i => x (i-51)
def inlet (x : Row) (p : Int) := prior (west x) p

theorem advance (s : Line) (t m : Nat) (i : Int) :
    run (row s) (t+17*m) i=run (row s) t (i-↑(17*m:Nat)) := by
  rw [orbit,orbit,now,now,show i+244-↑(t+17*m:Nat)=i-↑(17*m:Nat)+244-↑t by omega]
  unfold lane clock
  rw [show (t+17*m)%17=t%17 by omega]

theorem slide (s : Line) (t : Nat) :
    west (run (row s) t)=run (row s) (t+51) := by
  funext i
  exact (advance s t 3 i).symm

theorem entered (s : Line) (t : Nat) (p : Int) :
    inlet (run (row s) t) p=prior (run (row s) (t+51)) p := by
  rw [inlet,slide]

variable {w : Word} {i k : Nat} {p : Int} (q : Unmarked w)

include q

theorem admits (t : Nat) (p : Nat) :
    inlet (run (board w) t) p≠[] ↔
      ∃i,t=period*(w.length+p+i)+16 ∧ w[i]?=some true := by
  rw [board,entered,prior,nonempty,←board,ready q,arriving]
  apply exists_congr
  intro i
  apply and_congr_left
  intro _
  omega

theorem arrives (g : w[i]?=some true) (e : ↑k-p=↑w.length+↑i) :
    let x := run (board w) (period*k+16)
    let r := tip p (odd w.length)-51
    x (r-2)=false ∧ x r=true ∧ inlet x p=[false,true] ∧
      set x r false=run (board (w.set i false)) (period*k+16) := by
  have z := slide (line w) (period*k+16)
  rw [show period*k+16+51=period*k+67 by omega] at z
  obtain ⟨u,_⟩ := rails q g e
  have a := token q g e
  have b := (live_pair q e g).1
  rw [board,←z] at u a b
  exact ⟨by rw [oldSite,west,show tip p (odd w.length)-2-51=tip p (odd w.length)-51-2 by omega] at u;exact u,
    a,b,cut_input q g e⟩

theorem departure (g : w[i]?=some true) (e : ↑k-p=↑w.length+↑i) :
    let x := run (board w) (period*k+16)
    let r := tip p (odd w.length)
    let y := run x 50
    let z := run y 1
    y (r-1)=true ∧ y r=false ∧ y (r+1)=false ∧
      z (firstSite p (odd w.length))=odd w.length ∧ z r=true ∧
      fresh z p=[odd w.length,true] ∧
      set z r false=run (board (w.set i false)) (period*k+67) := by
  dsimp only
  rw [←run_add,←run_add,show period*k+16+50=period*k+66 by omega]
  obtain ⟨a,b,c⟩ := contact q g e
  exact ⟨a,b,c,(rails q g e).2,token q g e,(live_pair q e g).2,cut_output q g e⟩

end Rule30.ForwardLoom.Forge.Drive
