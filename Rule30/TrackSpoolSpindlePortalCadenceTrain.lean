import Rule30.TrackSpoolSpindlePortalCadenceWall

/-!
A genuine finite fifteen-tick pulse train supplies exactly the
prefix of the same computation, through every complete available
instruction. This assertion says nothing about the uncontrolled
continuation after the train.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence

variable {x : Tape} {n i : Nat} {b : Bool} {s : State}

theorem tape (x : Tape) (n : Nat) : RingScan.row x (-↑n)=x n := by
  simp [RingScan.row]

theorem edges (x : Tape) (l : 2≤n) (t : Nat) :
    Ruler.frame (RingScan.row x) t (-↑n+1)=(trit x n t).bit ∧
    (Ruler.frame (RingScan.row x) t (-↑n+1) ||
      Ruler.frame (RingScan.row x) t (-↑n+2))=(trit x n t).opened := by
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm] at h
  subst n
  rw [←Board.rowShift,show -↑(r+2:Nat)+(1:Int)= -↑(r+1:Nat) by omega,
    show -↑(r+2:Nat)+(2:Int)= -↑r by omega,tape,tape,trit,Growth.decode]
  cases steps x t r <;> cases steps x t (r+1) <;> decide

theorem supply (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b)) :
    Beats (RingScan.row x) (-↑n) i := by
  induction i generalizing x with
  | zero => intro v e;omega
  | succ i ih =>
    intro k e
    cases k with
    | zero =>
      rw [Nat.mul_zero,Ruler.origin]
      have z : trace (steps x 15) n 15=pulse :=
        Renew.prefixTrain (r:=1) (AndWave.exactFront h) (by omega)
      have r : Future x n pulse.reverse := by
        change trace (steps x 15) n 15=pulse.reverse.reverse
        rwa [List.reverse_reverse]
      intro t a
      have p := edges x l t
      rw [nth r a] at p
      exact p
    | succ k =>
      rw [show 15*(k+1)=15+15*k by omega,Ruler.add,←Board.rowShift]
      exact ih (Race.consume (r:=1) (by decide) h) k (by omega)

theorem installedAt (h : Window x n 45 (word s).testBit) :
    Holds (RingScan.row x) (-↑n) s := by
  intro i l
  rw [show -↑n-(↑i:Int)= -↑(n+i:Nat) by omega,tape,h i l]

theorem launch (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (w : Window x n 45 (word s).testBit) :
    Holds (RingScan.row x) (-↑n) s ∧ Beats (RingScan.row x) (-↑n) i :=
  ⟨installedAt w,supply l h⟩

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
