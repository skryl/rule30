import Rule30.TrackToggleDevice

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

theorem loaded (u : Word) (t : Nat) (i : Int) :
    (node u (t+1) i).armed=true ↔ i=0 ∧ t+1≤body u+2 := by
  induction t with
  | zero =>
    change (input u (i+1-1) && !input u (i+1) && !input u (i+1+1))=true ↔ _
    rw [show i+1-1=i by omega,show i+1+1=i+2 by omega]
    simp [and_assoc,single]
  | succ t ih =>
    rw [nodeNext,tick]
    simp only [warm,ite_true,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨⟨rfl,f⟩,w⟩
      rw [node,rawProjection] at w
      have z : t+1≠body u+2 := by
        intro e
        rw [(TrackStripe.lab u _ f).mpr e] at w;contradiction
      exact ⟨rfl,by omega⟩
    rintro ⟨rfl,f⟩
    refine ⟨⟨rfl,by omega⟩,?_⟩
    rw [node,rawProjection]
    exact (show ∀b : Bool,b≠false → b=true by decide) _
      (fun e => by have y := (TrackStripe.lab u _ (by omega)).mp e;omega)

theorem fire (u : Word) (t : Nat) (i : Int) :
    ((node u (t+1) i).armed=true ∧ (node u (t+1) i).core.rawBit=false)
        ↔ i=0 ∧ t+1=body u+2 := by
  rw [loaded,node,rawProjection]
  constructor
  · rintro ⟨⟨rfl,f⟩,z⟩;exact ⟨rfl,(TrackStripe.lab u _ f).mp z⟩
  rintro ⟨rfl,z⟩
  exact ⟨⟨rfl,by omega⟩,(TrackStripe.lab u _ (by omega)).mpr z⟩

theorem pulsePath (u : Word) (t : Nat) (i : Int) :
    (node u (t+1) i).pulse=true ↔ i≤0 ∧ i+↑t=(body u:Int)+2 := by
  induction t generalizing i with
  | zero =>
    change false=true ↔ _
    constructor
    · intro h;contradiction
    intro h;omega
  | succ t ih =>
    rw [nodeNext,tick]
    simp only [warm,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',fire,ih];omega

theorem boot (u : Word) (t : Nat) :
    (node u t (edge u)).pulse=true ↔ t=2*epoch u+1 := by
  cases t with
  | zero => simp [node,evolve,startDevice]
  | succ t =>
    rw [pulsePath,TrackStripe.formula]
    unfold edge;omega

end Rule30.TrackToggle
