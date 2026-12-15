import Rule30.WatchHeadSirenPath

/-!
The 155-cell stationary receiver background translates by 29 rays
in two ticks of the right-moving frame. This gives access to every
spatial phase without a clock input to the test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Ruler (frame)
open Queue.Tower (Tail)

def tile : Nat := 0x1295b641151d744caa71b20559cc192a085fd16
def wall (d : Int) : Row := fun i => tile.testBit ((d-i)%155).toNat

set_option maxHeartbeats 1000000 in
theorem packed (i : Fin 155) : tile.testBit i.val=Watched.Control.ground 0 i.val := by
  decide +revert +kernel

theorem atOffset (d : Int) (i : Nat) : wall d (d-i)=Watched.Control.ground 0 i := by
  rw [wall,show ((d-(d-↑i))%155).toNat=i%155 by omega]
  exact (packed ⟨_,Nat.mod_lt i (by decide)⟩).trans (Queue.Tower.period 0 i)

theorem agrees {x : Row} {d : Int} (a : Tail x d) (i : Int) (h : i≤d) :
    x i=wall d i := by
  rw [show i=d-↑(d-i).toNat by omega,a,atOffset]

theorem residue (d j : Int) (t : Nat) :
    frame (wall d) t j=frame (wall ((d-j)%155)) t 0 := by
  suffices ∀ s, run (wall d) t (j+s)=run (wall ((d-j)%155)) t s by
    rw [frame,frame,this,Int.zero_add]
  induction t with
  | zero =>
    intro s
    simp only [run,wall]
    congr 2
    omega
  | succ t ih =>
    intro s
    rw [run,run,step,step,Int.add_sub_assoc,Int.add_assoc,ih,ih,ih]

theorem jump (i : Fin 155) :
    frame (wall i.val) 2 0=wall (↑i.val+29) 0 := by decide +revert +kernel

theorem shift (d : Int) : frame (wall d) 2=wall (d+29) := by
  funext i
  let v : Fin 155 := ⟨((d-i)%155).toNat,by omega⟩
  rw [residue,show (d-i)%155=↑v.val by unfold v;dsimp;omega,jump]
  rw [wall,wall]
  congr 2
  unfold v;dsimp;omega

theorem advance (d : Int) (n : Nat) : frame (wall d) (2*n)=wall (d+29*↑n) := by
  induction n with
  | zero => simp [Ruler.origin]
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add,ih,shift,show d+29*↑n+29=d+29*↑(n+1:Nat) by omega]

theorem align (d i : Int) :
    ∃ n : Nat, n<155 ∧ (d+29*↑n-i)%155=44 := by
  refine ⟨((139*(44+i-d))%155).toNat,by omega,?_⟩
  omega

end Rule30.Rotor.Front.Pair.Compass.Perch
