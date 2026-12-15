import Rule30.DoubleTapeByteTable

/-! Hold or signed unit update on eight raw data cells. These
observations are staggered in time. The seven-to-eight link closes
62 ticks after the opening, with arbitrary material above ray 203. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
open Ruler

def number (a b c d e f g h : Bool) := value a b c d e f+64*g.toNat+128*h.toNat
def old (x : Row) := initialValue x+64*(x 116).toNat+128*(x 94).toNat
def new (x : Row) := result x+64*(frame x 49 116).toNat+128*(frame x 62 94).toNat
def addend (p hit : Bool) := if hit then (if p then 1 else 255) else 0

def Ready (x : Row) (n : Nat) (p a b c d e f g h : Bool) :=
  Ripple.Ready x n p a b c d e f ∧ Fits x 94 34 (bottom p g h)

variable {x : Row} {n : Nat} {p a b c d e f g h : Bool}

theorem Ready.packed (s : Ready x n p a b c d e f g h) :
    (window p a b c d e f g h (decide (n=0))).Has x 94 := by
  have v := s.1.packed
  change Fits x 128 76 (control p a b c d e f (decide (n=0))).word at v
  exact s.2.join v (opening _ _ _).1

theorem Ready.open (s : Ready x n p a b c d e f g h) :
    old x=number a b c d e f g h := by
  obtain ⟨_,u,v⟩ := opening p g h
  have k : x 116=g := (s.2 22 (by decide)).trans u
  have l : x 94=h := (s.2 0 (by decide)).trans v
  rw [old,number,k,l,s.1.open]

set_option maxHeartbeats 2000000 in
theorem Ready.writes (s : Ready x n p a b c d e f g h) :
    let pulse := active p a b c d e f (decide (n=0))
    frame x 49 116=(g ^^ pulse) ∧
    frame x 62 94=(h ^^ (pulse && (g == p))) := by
  obtain ⟨u,v⟩ := table p a b c d e f g h (decide (n=0))
  have a1 := (s.packed.run 49).showBit u
  have a2 := (s.packed.run 62).showBit v
  exact ⟨a1,a2⟩

set_option maxHeartbeats 2000000 in
private theorem arithmetic (p a b c d e f g h hit : Bool) :
    let pulse := active p a b c d e f hit
    (value a b c d e f+changeBy p hit)%64+
      64*(g ^^ pulse).toNat+128*(h ^^ (pulse && (g == p))).toNat=
      (number a b c d e f g h+addend p hit)%256 := by
  decide +revert +kernel

theorem Ready.command (s : Ready x n p a b c d e f g h) :
    old x=number a b c d e f g h ∧ frame x 1 200=decide (n=0) ∧
    new x=(old x+addend p (frame x 1 200))%256 := by
  obtain ⟨u,v,w⟩ := s.1.command
  obtain ⟨k,l⟩ := s.writes
  refine ⟨s.open,v,?_⟩
  rw [new,k,l,w,u,v,s.open]
  exact arithmetic _ _ _ _ _ _ _ _ _ _

theorem Ready.link67 (s : Ready x n p p p p p p p g h) (r : Bool) :
    frame (setRay (frame x 42) 128 r) 7 116=(g ^^ (r ^^ p)) := by
  have u := seventh p g h (decide (n=0))
  refine force (hit:=decide (n=0)) ?_ ?_
    (((s.packed.run 42).toggle 34).run 7 |>.showBit u) r
  · simpa [enable] using s.1.writes.2.2
  rw [←add]
  simpa [active,enable] using s.writes.1

theorem Ready.link78 (s : Ready x n p p p p p p p p h) (r : Bool) :
    frame (setRay (frame x 49) 116 r) 13 94=(h ^^ (r ^^ p)) := by
  have u := eighth p h (decide (n=0))
  refine force (hit:=decide (n=0)) ?_ ?_
    (((s.packed.run 49).toggle 22).run 13 |>.showBit u) r
  · simpa [active,enable] using s.writes.1
  rw [←add]
  simpa [active,enable] using s.writes.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
