import Rule30.ForwardLoomCarouselFinite

/-! The three physical contacts feed a real downstream computation.
After an intervention the two new values survive, so further windows
use those values in order with the next generated input. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Recurrent (frame frame_add)
open Braid.Scan (rule110)

def pin (x : Row) (t : Nat) := run x (13*t) (7-6*↑t)

variable {x y : Row} {a b c : Bool}

theorem positions (h : Packet x (load gate y) (bits a b c)) (p : Pair) :
    frame x (when p) 7=a ∧ frame x (575+when p) 7=b ∧ frame x (1150+when p) 7=c := by
  rw [gate,load.add,load.add,load.add] at h
  rw [show 1150=575+575 by decide,frame_add x 575,frame_add,frame_add x 575]
  exact ⟨exposed h p,exposed (rotateBit h) p,exposed (rotateBit (rotateBit h)) p⟩

theorem contact (v : Row) (d : Nat) (j : Int) (k : Nat) (p : Pair) :
    let x := board v d j
    let t := date d k
    let i := j+↑k
    pin x (t+when p)=layer v d (i-1) ∧
    pin x (t+(575+when p))=layer v d i ∧
    pin x (t+(1150+when p))=layer v d (i+1) := by
  have h := positions (reached v d j k) p
  rw [←frame_add,←frame_add,←frame_add] at h
  exact h

def Port (x v : Row) (d : Nat) (i : Int) (a b c : Bool) :=
  Packet x (load gate (load erase (deck v d (i+1)))) (bits a b c)

variable {v : Row} {d : Nat} {i : Int}

theorem more (g : Packet x (load erase (deck v d (i+1))) (bits a b c)) :
    Port (frame x (39+latency d)) v d (i+1) a b (layer v d (i+2)) := by
  have r := reset g
  have f : Packet (frame x 39) (load (stage v d (i+1)) (deck v d (i+1+1)))
      (bits a b false) := ⟨r.base.trans (installed _ _ _),r.word⟩
  rw [stage,load.add,load.add] at f
  rw [frame_add,show i+2=i+1+1 by omega]
  exact place f

theorem Port.forward (g : Port x v d i a b c) :
    Port (frame x (stride d)) v d (i+1) b c (layer v d (i+2)) := by
  rw [show stride d=1767+(39+latency d) by unfold stride;omega,frame_add]
  exact more (result g)

def revise (x : Row) (b c u r s : Bool) (d : Nat) :=
  frame (trial x b c u r s) (39+latency d)

theorem repeated (g : Port x v d i a b c) (u r s : Bool) :
    Port (revise x b c u r s d) v d (i+1) r s (layer v d (i+2)) :=
  more (allEight g u r s)

theorem Port.out (g : Port x v d i a b c) : pin x 1767=rule110 a b c :=
  (taps (result g)).2.2

theorem three (g : Port x v d i a b c) (u r s : Bool) :
    let x' := trial x b c u r s
    let y := frame x' (39+latency d)
    let e := layer v d (i+2)
    let f := layer v d (i+3)
    (x' 4=r ∧ x' 6=s ∧ x' 7=rule110 u r s) ∧
      pin y 1767=rule110 r s e ∧ pin (frame y (stride d)) 1767=rule110 s e f := by
  have h := repeated g u r s
  have h2 := h.forward.out
  rw [show i+1+2=i+3 by omega] at h2
  exact ⟨taps (allEight g u r s),h.out,h2⟩

theorem diagnostic (v : Row) (d : Nat) (j : Int) (k : Nat) (u r s : Bool) :
    let x := frame (board v d j) (date d k)
    let i := j+↑k
    let x' := trial x (layer v d i) (layer v d (i+1)) u r s
    let y := frame x' (39+latency d)
    let e := layer v d (i+2)
    let f := layer v d (i+3)
    (x' 4=r ∧ x' 6=s ∧ x' 7=rule110 u r s) ∧
      pin y 1767=rule110 r s e ∧ pin (frame y (stride d)) 1767=rule110 s e f :=
  three (reached v d j k) u r s

end Rule30.ForwardLoom.Carousel
