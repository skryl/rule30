import Rule30.QueueDialAftertoneWindow

/-! A comparison of the complete eastern spacetime diagrams. Any fixed temporal and spatial phase can be included. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "beginAt" => Quadrant.instant
local notation "dateAt" => Quadrant.beat
local notation "pointAt" => Quadrant.point
local notation "slots" => Quadrant.count


abbrev View := Nat × Int × (Nat → Nat → Bool)

def view (M h : Nat) (x : Row) (i : Int) (t : Nat) : View :=
  (t%M,(i+↑t)%↑M,fun u k => frame x (t-h+u) (i+1+↑k))

variable (p : CTS.Program) (w : Word) (n d : Nat)

theorem matching (a : Nat) (odd : d%2=1) (b : a≤3*n+1) (h t : Nat) (l : h<t) :
    view (2^a*d) h (bed p w) (Bearing.ray p w n) (t+offset p w n d)=
      view (2^a*d) h (bed p w) (Bearing.ray p w n) t := by
  have v : (offset p w n d)%(2^a*d)=0 := by simpa using residue p w n d a b 0
  obtain ⟨k,z⟩ := Nat.dvd_of_mod_eq_zero v
  have g : (Bearing.ray p w n+↑(t+offset p w n d:Nat))%↑(2^a*d:Nat)=
      (Bearing.ray p w n+↑t)%↑(2^a*d:Nat) := by
    rw [z,Int.natCast_add,Int.natCast_mul (2^a*d) k,←Int.add_assoc,Int.add_mul_emod_self_left]
  rw [view,view,g,residue p w n d a b t]
  congr 2
  funext u j
  rw [show t+offset p w n d-h+u=t-h+u+offset p w n d by omega]
  exact (twin p w n d odd _ (by omega : 0<t-h+u)).2 _ (by omega)

theorem inverse (odd : d%2=1) (m : Nat) :
    run (bed p w) (dateAt p w n m+offset p w n d) (pointAt p w n m+↑(offset p w n d))=
      !Quadrant.read p w n m := by
  have g := (shifted p w n d odd m).1
  simp only [Int.add_sub_cancel] at g
  exact Bool.eq_not_of_ne g

theorem angularCopy (m : Nat) :
    Bearing.angle (pointAt p w n m+↑(offset p w n d)) (dateAt p w n m+offset p w n d)=92 := by
  rw [material,Quadrant.angle]

theorem bit (odd : d%2=1) (live : flow p w n≠[]) (m : Nat) :
    run (bed p w) (dateAt p w n m+offset p w n d) (pointAt p w n m+↑(offset p w n d))=true
      ↔ (flow p w n).head?≠some true := by
  rw [inverse p w n d odd,Ne,←Quadrant.reads p w n live m]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
