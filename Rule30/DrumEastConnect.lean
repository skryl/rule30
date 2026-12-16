import Rule30.DrumEastCausal

/-! One off-register bit supplies permanent repeated pins and lamp
decisions on a common ultimately periodic west. Positions drift west. -/
namespace Rule30.DrumEast.Connect
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
open DrumPitch
open DrumMirror.Rail (shift shifted)

open Rotor.Front.Pulse (eventuallyRepeats half_period)

theorem stage_add (x : Row) (k j : Nat) :
    Carry.stage x (k+j)=Carry.stepBy (Carry.stage x k) j := by
  induction j with
  | zero => rw [Nat.add_zero,Carry.stepBy_zero]
  | succ j ih =>
    rw [Nat.add_succ,Carry.rowStep,ih,Carry.stepBy_add]

variable (p : Carry.Policy) (n m : Nat) (b : Bool) (tail : Row)

theorem onward (j : Nat) :
    Carry.Live p n j (Carry.stage (row p n m b tail) (entry m+Carry.due n j))
      (Carry.state p true b j).1 (Carry.state p true b j).2 := by
  rw [stage_add]
  exact (live p n m b tail).epoch j

theorem periodic (a d : Nat) (hd : 0<d) (cycle : ∀j, a≤j → p (j+d)=p j) :
    eventuallyRepeats (row p n m b tail) := by
  have same (j k : Nat) (l : a≤j) : Carry.tape p n (j+d) k=Carry.tape p n j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [Carry.tape,Carry.tape,cycle j l,show j+d+1=j+1+d by omega,ih _ (by omega)]
  have pos : 0<Carry.due n d := Nat.mul_pos (by unfold Carry.span;omega) hd
  have eq : Carry.due n (a+d)=Carry.due n a+Carry.due n d := by
    rw [Carry.due,Nat.mul_add];rfl
  let u := entry m+Carry.due n (a+d)
  let v := entry m+Carry.due n a
  have delta : u=v+Carry.due n d := by unfold u v;omega
  apply half_period (39*u) (39*v) (57*Carry.due n d) (-12-57*(u:Int)) (by omega)
  intro i l
  let j := i+12+57*(u:Int)
  have neg : j<0 := by unfold j;omega
  have s := (onward p n m b tail (a+d)).left j neg
  have t := (onward p n m b tail a).left j neg
  rw [Carry.stage,Carry.west,same a _ (Nat.le_refl _)] at s
  rw [Carry.stage,Carry.west] at t
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*u:Nat)=j-12-18*(u:Int) by unfold j;omega,
    show i+↑(57*Carry.due n d:Nat)+↑(39*v:Nat)=j-12-18*(v:Int) by unfold j;omega]
  exact s.trans t.symm

def keep : Carry.Policy := fun _ => (true,false)

theorem fixedWest : eventuallyRepeats (row keep n m b tail) :=
  periodic keep n m b tail 0 1 (by decide) (fun _ _ => rfl)

theorem fixedPair (j : Nat) : Carry.state keep true b j=(true,b) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Carry.state,ih];cases b <;> rfl

theorem repeatBit (j k : Nat) (l : k≤n) :
    let x := row keep n m b tail
    let d := entry m+Carry.due n j
    Penta.Tern.pin x d=b ∧ Penta.Tern.lamp x (d+(5*k+2))=b ∧
      Penta.Tern.lamp x (d+(5*k+4))=false := by
  dsimp only
  have h := onward keep n m b tail j
  rw [fixedPair] at h
  rw [← Carry.pinAt,← Carry.probeAt,← Carry.probeAt,stage_add _ _ (5*k+2),stage_add _ _ (5*k+4)]
  refine ⟨h.arrival,?_,?_⟩
  · simpa [Carry.col,Carry.bit] using h.show l true
  simpa [Carry.col,Carry.bit] using h.show l false

theorem repeatReversed (j : Nat) :
    run (reroute (row keep n m b tail) m) (432+39*Carry.due n j)
      (site m-411-18*(Carry.due n j:Int))=(!b) := by
  have h := (causal keep n m b tail).epoch j
  rw [fixedPair] at h
  have a := h.arrival
  unfold Carry.stepBy Recurrent.frame altered at a
  rw [Recurrent.translate,← run_add] at a
  change _=(!b) at a
  rw [← a]
  have := geometry m
  unfold anchor
  congr 1 <;> omega

end Rule30.DrumEast.Connect
