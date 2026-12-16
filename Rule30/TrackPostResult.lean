import Rule30.TrackPostFork

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)
open TrackRay (command)

def Stop (u : Word) (P : CTS.Program) :=
  ∃a,TrackStripe.Trigger u (a+1) ∧ Report u P true a ⟨0,P.positive⟩

theorem detector {u : Word} (h : u≠[]) (P : CTS.Program) :
    Stop u P ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  have e : Init u 0 u true := ⟨rfl,rfl⟩
  have f : TrackStripe.Trigger u (epoch u+1) := by
    rw [TrackStripe.formula];exact TrackStripe.lowAt u
  constructor
  · rintro ⟨a,l,r⟩
    have z : a=epoch u := Nat.succ.inj (First.unique l f)
    exact verify h r e z
  intro g
  exact ⟨_,f,complete h e g⟩

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    Stop (Twin.Fixed.seed p s) Twin.Fixed.program ↔ Halts (Two.step p) (Two.stopped p) s :=
  (detector (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem active (h : ¬Halts (Two.step p) (Two.stopped p) s) :
    let u := Twin.Fixed.seed p s
    let P := Twin.Fixed.program
    ¬Stop u P ∧ ∀k,0<k → ∃b v,command P u k=b::v ∧
      Arm (input u) (post P u k) (age P u k) ∧
      (∀c,Sample (input u) (post P u k) (3*k) c ↔ c=b) ∧
      (post P u k)+2^(3*k)≤post P u (k+1) := by
  dsimp only
  refine ⟨fun z => h ((fixed p s).mp z),?_⟩
  intro k w
  have v : command Twin.Fixed.program (Twin.Fixed.seed p s) k≠[] :=
    fun z => h ((Twin.Fixed.correct p s).mp ⟨k,z⟩)
  obtain ⟨b,t,e⟩ := List.exists_cons_of_ne_nil v
  exact ⟨b,t,e,armAt w,accepts (nonempty p s) w e,spacing w⟩

end Rule30.TrackPost
