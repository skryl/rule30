import Rule30.MarchMaskRay

namespace Rule30.MovingReel.March.Mask
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d v : Bool} {n i : Nat}
open Toggle (pad model sense result head cmd cargo payload orders sameHead strip operating)

def stageIn (v : Bool) (p : Row) := route (Duo.gate fun x _=>x) (route (stage v) (load v p))
def install (f : Fifo.Gate) (v : Bool) (p : Row) := Duo.install ⟨f,0⟩ (stageIn v p)

theorem handover (w : Echo.West z (stageIn v p)) (h : Has z (live b a)) :
    Echo.West (strip z) (load v p) ∧ Has (strip z) (record v a b) := by
  have q := Duo.active (p:=route (stage v) (load v p)) (f:=fun x _=>x) w h
  have u := arrange v a b q.2.2.1 q.2.2.2
  rw [Echo.compose,show 5+(stage v).length=8 from rfl] at u
  exact u

variable {f : Fifo.Gate}

theorem contact (w : Echo.West z (install f v p)) (h : Has z (live a b)) :
    let y := Tap.ask z ⟨f,0⟩
    y (-1)=(f a b ^^ v) ∧ Echo.West y (Toggle.head p (f a b ^^ v)) ∧
      Has y (payload (f a b) b) := by
  have e := Duo.round (u:=⟨f,0⟩) (p:=stageIn v p) w h
  have s := handover e.1 e.2
  unfold Tap.ask
  exact decoding (z:=strip (Duo.next z ⟨f,0⟩)) (a:=f a b) (b:=b) (v:=v) (p:=p) s.1 s.2

theorem round (w : Echo.West z (install f v p)) (h : Has z (live a b)) :
    Echo.West (Toggle.next z ⟨f,0⟩) p ∧
    Has (Toggle.next z ⟨f,0⟩) (live (!(f a b)) (b ^^ (f a b ^^ v))) := by
  obtain ⟨_,e,r⟩ := contact w h
  rw [←Toggle.finish]
  exact Toggle.applyArm (f a b) b (f a b ^^ v) (z:=Tap.ask z ⟨f,0⟩) (p:=p) e r

theorem diagnostic (w : Echo.West z (install f v p)) (h : Has z (live a b)) (d : Bool) :
    Echo.West (Tap.act z ⟨f,0⟩ d) p ∧
    Has (Tap.act z ⟨f,0⟩ d) (live (!(f a b)) (b ^^ d)) := by
  obtain ⟨_,e,r⟩ := contact w h
  apply Toggle.applyArm (f a b) b d (z:=Switch.set (Tap.ask z ⟨f,0⟩) d) (p:=p)
  · intro j l
    change Switch.set (Tap.ask z ⟨f,0⟩) d j=Toggle.head p d j
    rw [Switch.set]
    split
    · subst j;cases d <;> rfl
    rw [e _ l,sameHead _ _ _ (by omega),sameHead _ d _ (by omega)]
  rw [Has,Center.words_equal (y:=Tap.ask z ⟨f,0⟩) (b:=0)
    (fun i _=>by rw [Switch.set,if_neg (by omega)])]
  exact r

end Rule30.MovingReel.March.Mask
