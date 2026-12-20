import Rule30.LampStopQuintTwinScript
import Rule30.LampStopQuintWireLocal

/-!
Seventy ticks of inverse preparation inspect a bounded part
of the continuation at each site. Each stage of the infinite
stream therefore has a well-defined western preparation.
-/
namespace Rule30.LampStop.Quint.Twin
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {x y : Row} {j c i : Int}

theorem localize (t : Table) (o : Bool)
    (h : ∀r,i+70≤r → r<j-28-13 → x r=y (r+c)) :
    install j t o x i=install (j+c) t o y (i+c) := by
  rw [install,install,stock,stock,put,put]
  by_cases p : i=j-14
  · rw [if_pos p,if_pos (by omega)]
  rw [if_neg p,if_neg (by omega)]
  have tr (a k : Int) : a+c-k=a-k+c := by omega
  simp only [setup,pre,mid,rear,decode,tr]
  apply Wire.card
  intro r hr _
  apply Wire.card
  intro s hs _
  apply Wire.card
  intro u hu _
  apply Wire.card
  intro v hv _
  apply Wire.at_face
  intro _
  apply Wire.card
  intro a ha _
  apply Wire.card
  intro d hd _
  apply Wire.card
  intro m hm _
  apply Wire.at_face
  intro z
  exact h _ (by omega) (by omega)

end Rule30.LampStop.Quint.Twin
