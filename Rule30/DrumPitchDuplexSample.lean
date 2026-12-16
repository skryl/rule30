import Rule30.DrumPitchDuplexOrbit

/-! Literal input and lamp coordinates, two simultaneous payload cells at every waiting boundary and a common eventually repeating western exterior. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Rotor.Front.Pulse (eventuallyRepeats half_period)

theorem stage_add (x : Row) (k d : Nat) : stage x (k+d)=stepBy (stage x k) d := by
  funext i
  rw [stepBy,frame,translated x k,stage,shifted,← run_add]
  congr 1 <;> omega

theorem periodic (p : Policy) (n : Nat) (u : Data) (tail : Row)
    (a d : Nat) (ha : 0<a) (hd : 0<d) (cycle : ∀j,a≤j → p (j+d)=p j) :
    eventuallyRepeats (row p n u tail) := by
  have same (j m : Nat) (l : a≤j) : tape p n (j+d) m=tape p n j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [tape,tape,show j+d+1=j+1+d by omega,ih _ (by omega)]
      simp only [slot,mode,lane,select,show j+d+1=j+1+d by omega,cycle j l,
        cycle (j+1) (by omega),if_neg (show j+d≠0 by omega),if_neg (show j≠0 by omega),
        if_neg (show j+1+d≠0 by omega),if_neg (show j+1≠0 by omega)]
  have pos : 0<due n d := Nat.mul_pos (by unfold blocks;omega) hd
  have eq : due n (a+d)=due n a+due n d := by rw [due,Nat.mul_add];rfl
  apply half_period (39*due n (a+d)) (39*due n a) (57*due n d)
    (-12-57*(due n (a+d):Int)) (by omega)
  intro i l
  let j := i+12+57*(due n (a+d):Int)
  have neg : j<0 := by unfold j;omega
  have z := (epoch p n u tail (a+d)).left j neg
  have v := (epoch p n u tail a).left j neg
  rw [stage,west,same a _ (Nat.le_refl _)] at z
  rw [stage,west] at v
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*due n (a+d):Nat)=j-12-18*(due n (a+d):Int) by unfold j;omega,
    show i+↑(57*due n d:Nat)+↑(39*due n a:Nat)=j-12-18*(due n a:Int) by unfold j;omega]
  exact z.trans v.symm

variable (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat)

theorem arrival : Penta.Tern.pin (row p n u tail) (due n j)=expected p j u := by
  rw [← pinAt]
  exact (epoch p n u tail j).arrival

theorem pins (i : Nat) (h : i<5*(n+1)) :
    Penta.Tern.pin (row p n u tail) (due n j+i)=(decide (i=0) && expected p j u) := by
  rw [← pinAt,stage_add]
  exact (epoch p n u tail j).pinTrace i h

theorem emits (k : Nat) (h : k≤n) :
    Penta.Tern.lamp (row p n u tail) (due n j+(5*k+2))=false ∧
    Penta.Tern.lamp (row p n u tail) (issue n j k)=expected p j u := by
  rw [← probeAt,← probeAt,issue,stage_add,stage_add (row p n u tail) (due n j) (5*k+4)]
  exact (epoch p n u tail j).lamps h

theorem quiet (e : active (mode p j)=false) :
    let x := row p n u tail
    let k := due n j
    run x (39*k) (7-18*(k:Int))=(!front (turn (lane p j) u)) ∧
    run x (39*k) (3-18*(k:Int))=(!rear (turn (lane p j) u)) := by
  have a := (epoch p n u tail j).entrance.data
  have z : source (mode p j) (turn (lane p j) u)=core (turn (lane p j) u) :=
    (show ∀g u,active g=false → source g u=core u by decide +kernel) _ _ e
  rw [z] at a
  exact ⟨(a 19 (by decide)).symm.trans (input _).2.2.2.2.2.1,
    (a 15 (by decide)).symm.trans (input _).2.2.2.2.2.2⟩

theorem second (e : 0<j) (a : active (mode p j)=true) :
    let x := row p n u tail
    let k := due n j
    run x (39*k) (4-18*(k:Int))=rear (turn (lane p j) u) := by
  have h := (epoch p n u tail j).entrance.data
  have t : mode p j=1 := by
    rw [mode,if_neg (by omega)] at a ⊢
    split at a <;> first | contradiction | simp_all
  rw [t] at h
  exact (h 16 (by decide)).symm.trans (input _).2.2.2.1

end Rule30.DrumPitch.Carry.Duplex
