import Rule30.TrackStripeBand

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

def Trigger (u : Word) (t : Nat) := First (fun s => run (input u) s 0=false) 0 t
def Open (u : Word) (a : Nat) := ∃t,Trigger u t ∧ t+body u=2*a

theorem formula (u : Word) : epoch u=body u+1 := by
  rw [epoch,Queue.formula];simp

theorem lab (u : Word) (t : Nat) (l : t≤body u+2) :
    run (input u) t 0=false ↔ t=body u+2 := by
  have e : edge u-2≤ -(t:Int) := by unfold edge;omega
  have y := frame u t _ e
  rw [Ruler.frame,show -(t:Int)+↑t=0 by omega] at y
  have z := even u
  unfold edge at *
  rw [y,phaseBit,input]
  split <;> simp <;> omega

theorem lowAt (u : Word) : Trigger u (body u+2) := by
  refine ⟨Nat.zero_le _,(lab u _ (Nat.le_refl _)).mpr rfl,?_⟩
  intro s _ h v
  have := (lab u _ (by omega)).mp v;omega

/-- Only the receiver at the left endpoint is armed, by a single
westward message from the first raw low at lab zero. -/
theorem opened (u : Word) (a : Nat) : Open u a ↔ a=epoch u := by
  constructor
  · rintro ⟨t,v,g⟩
    have := First.unique v (lowAt u);rw [formula];omega
  rintro rfl;exact ⟨_,lowAt u,by rw [formula];omega⟩

theorem negative {u : Word} (h : u≠[]) : edge u<0 := by
  obtain ⟨b,v,rfl⟩ := List.exists_cons_of_ne_nil h
  rw [edge,Queue.body];omega

theorem oscillator {u : Word} (h : u≠[]) (a : Nat) :
    let x := origin u a
    run (input u) a (x-2)=decide (a%2=1) ∧
    run (input u) a (x-1)=decide (a%2=1) ∧
    run (input u) a x=decide (a%2=0) := by
  dsimp only
  have r := negative h
  have f (i : Int) (g : edge u-2≤i) := frame u a i g
  unfold Ruler.frame at f
  rw [show origin u a-2=edge u-2+↑a by unfold origin;omega,
    show origin u a-1=edge u-1+↑a by unfold origin;omega,origin,
    f _ (by omega),f _ (by omega),f _ (by omega)]
  simp only [phaseBit,blank u (edge u-2) (.inl (by omega)),
    blank u (edge u-1) (.inl (by omega)),beginAt]
  by_cases b : a%2=1
  · simp [b,r,show edge u-2<0 by omega,show edge u-1<0 by omega]
  simp [b,show a%2=0 by omega]

end Rule30.TrackStripe
