import Rule30.MarchToggleRay

namespace Rule30.MovingReel.March.Toggle
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d : Bool} {n i : Nat}

/-! A single command cell controls a toggle without losing the other
operand. The payload returns under either forced value. -/

theorem replace (w : Echo.West z (load p)) (h : Has z (record a b)) (d : Bool) :
    Echo.West (station (Switch.set (sense z) d) 5) p ∧
    Has (station (Switch.set (sense z) d) 5) (live (!a) (b ^^ d)) := by
  obtain ⟨_,e,r⟩ := decoding w h
  apply applyArm a b d
  · intro j l
    change Switch.set (sense z) d j=head p d j
    rw [Switch.set]
    split
    · subst j;cases d <;> rfl
    rw [e _ l,sameHead _ a _ (by omega),sameHead _ d _ (by omega)]
  rw [Has,Center.words_equal (y:=sense z) (b:=0)
    (fun i _=>by rw [Switch.set,if_neg (by omega)])]
  exact r

def stageIn (p : Row) := route (Duo.gate fun x _=>x) (route stage (load p))
def strip (z : Row) := station z 8
def operating (z : Row) := sense (strip z)

theorem handover (w : Echo.West z (stageIn p)) (h : Has z (live b a)) :
    Echo.West (strip z) (load p) ∧ Has (strip z) (record a b) := by
  have q := Duo.active (p:=route stage (load p)) (f:=fun x _=>x) w h
  have u := arrange a b q.2.2.1 q.2.2.2
  rw [Echo.compose,show 5+stage.length=8 by decide] at u
  exact u

theorem recover (w : Echo.West z (stageIn p)) (h : Has z (live b a)) :
    operating z (-1)=a ∧ Echo.West (station (operating z) 5) p ∧
      Has (station (operating z) 5) (live (!a) (b ^^ a)) := by
  have q := handover w h
  obtain ⟨g,e,r⟩ := decoding q.1 q.2
  exact ⟨g,applyArm a b a e r⟩

theorem more (e : Agree p q n) : Agree (stageIn p) (stageIn q) n := by
  have h : Agree (head p false) (head q false) (n+65) := Echo.through e (orders false)
  have a : Echo.Close (pad p) (pad q) n := fun _ l=>h _ (by omega) (by omega)
  have b : Agree (load p) (load q) n :=
    fun _ l r=>Echo.wireClose a _ _ _ (by omega)
  have c := Echo.through (Echo.through b stage) (Duo.gate fun x _=>x)
  exact fun _ l r=>c _ (by omega) r

end Rule30.MovingReel.March.Toggle
