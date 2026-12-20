import Rule30.LampStopCarrier29MeterWrite

/-! Causal transfer. Changing one generated zero in any record advances the downstream odometer by one count. -/
namespace Rule30.LampStop.Carrier29.Meter
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048
open Arithmetic

def tail (u v : List Bool) (i : Nat) :=
  let w := u++false::v
  v ++ List.replicate (slots i w.length-w.length) false

def edit (u v : List Bool) (i : Nat) (b : Bool) :=
  Quad.Pulse.Beat.Toggle.Meet.force (frame (load (u++false::v) i b) (date u+156))
    (port u+230) true

def remaining (u v : List Bool) (i : Nat) := 361+cost (tail u v i)
def phaseAt (u v : List Bool) (i : Nat) := 161+5*(tail u v i).length

variable (u v : List Bool) (i : Nat) (b : Bool)

theorem padded : pad i (u++false::v)=u++false::tail u v i := by
  simp [pad,tail]

theorem inside : (1:Int)-↑(port (pad i (u++false::v)))≤pin u := by
  rw [padded,pin]
  simp [port];omega

theorem lowered :
    frame (load (u++false::v) i b) (date u) (pin u)=true ∧
    frame (load (u++false::v) i b) (date u+156) (pin u)=false ∧
    ∀j,edit u v i b j=(if j=pin u then true else
      frame (load (u++false::v) i b) (date u+156) j) := by
  have a : ∀t, frame (load (u++false::v) i b) t (pin u)=
      frame (board true (pad i (u++false::v))) t (pin u) :=
    fun t => Ruler.same (fun _ l => unaltered l) t _ (inside u v i)
  refine ⟨?_,?_,fun _ => rfl⟩
  · rw [a,padded];exact (literal true false u _).1
  · rw [a,padded];exact (literal true false u _).2

theorem reaches : Arrival (edit u v i b) (port (pad i (u++false::v))) (phaseAt u v i)
    (remaining u v i) := by
  have h := extra u (tail u v i)
  rw [←padded] at h
  apply same h
  intro j l
  rw [(lowered u v i b).2.2,only,←padded]
  rw [Ruler.same (x:=load (u++false::v) i b) (y:=board true (pad i (u++false::v)))
    (fun _ m => unaltered m) _ _ l]

theorem arrival :
    date u+156+remaining u v i=date (pad i (u++false::v))+29 := by
  rw [padded]
  exact later u (tail u v i)

theorem raised :
    Contact (frame (edit u v i b) (remaining u v i)) (port (pad i (u++false::v)))
      i ((u++false::v).count true+1) := by
  have h := trigger (u++false::v) i b
  have g := reaches u v i b
  have d := arrival u v i
  have a := aligned i (u++false::v)
  have l : date u+156≤date (pad i (u++false::v)) := by
    unfold remaining at d
    omega
  have r := track (a:=2) h a (installed _ _ _) l
  have z : strip (edit u v i b) (port (pad i (u++false::v)))=
      strip (frame (load (u++false::v) i b) (date u+156)) (port (pad i (u++false::v))) := by
    have f := inside u v i
    funext j
    rw [strip,strip,(lowered u v i b).2.2,if_neg (by omega)]
  rw [←z] at r
  apply at_time g _ r
  · obtain ⟨q,e⟩ := phase i (u++false::v)
    exact ⟨q,by omega⟩
  · have := h.aligned
    have := g.aligned
    omega

theorem decoded :
    meter.decode mask (strip (frame (edit u v i b) (remaining u v i))
      (port (pad i (u++false::v)))) (i+1)=((u++false::v).count true+1)%2^(i+1) :=
  (raised u v i b).decode

end Rule30.LampStop.Carrier29.Meter
