import Rule30.LampStopOctaveRoute

/-!
A section can route two inputs to four distinct arrival states. One input
arrives from the preceding computation. The other occupies a single site
in this section at the time the first arrives. All four cases have an
identical Rule 30 continuation to the west at the handoff time.
-/
namespace Rule30.TrackSpool.Quotient.Field.Fork
open LampStop.Octave
open Grid.Revisit.PhaseCounter
open HiddenFollow.Phase hiding load
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open Bridge (Arrival)
open Packet (Has evolve)
open Ruler (frame)

set_option exponentiation.threshold 1400

/-- The source and destination indices can vary independently. -/
def duration (i k : Fin 8) := 879+Lane.a.offset k-Lane.b.offset i

def verify (i k : Fin 8) (q cert : Nat) :=
  let n := Lane.b.offset i
  let s := Lane.a.state k
  let u := seed .ba i q
  Wheel.steady Lane.b.template q n && clear (duration i k) (43+n) u &&
    TagRelay.Sixteen.Ending.check s.width s.code (duration i k)
      (1194+(Lane.b.state i).width) u 0xffffffffffffffff cert

theorem times : ∀i k,
    Lane.b.offset i+duration i k=879+Lane.a.offset k ∧
    (43+(879+Lane.a.offset k))%34=(Lane.a.state k).phase%34 := by
  decide +kernel

variable {z w : Row} {j : Int} {i k : Fin 8} {q c : Nat}

theorem track (h : (Lane.b.state i).On z j)
    (u : Strip z (j-1194) 1194 (Wheel.layer Lane.b.template q (Lane.b.offset i)))
    (e : verify i k q c=true) :
    (Lane.a.state k).On (frame z (duration i k)) (j-1194) ∧
    ∀r,r<duration i k → Border (frame z r) (j-1194) (43+Lane.b.offset i+r) := by
  let m := j-1194
  have g : Has (view z m) 0 1194 (Wheel.layer Lane.b.template q (Lane.b.offset i)) := by
    intro r l
    rw [view,Int.zero_add]
    exact (u r l).symm
  have r : Has (view z m) (0+↑(1194:Nat)) (Lane.b.state i).width (Lane.b.state i).code := by
    intro p l
    rw [view,show m+(0+↑(1194:Nat)+↑p)=j+↑p by unfold m;omega]
    exact (h p l).symm
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at e
  obtain ⟨p,v⟩ := (TagRelay.Sixteen.Ending.begin (g.append r)).advance e.2
  rw [Tap.plane] at p
  constructor
  · intro r l
    have y := p r l
    rw [Int.zero_add] at y
    exact y.symm
  intro t l
  refine ⟨evolve (seed .ba i q) t,?_,cleared e.1.2 l⟩
  intro r d
  have y := v t l r d
  rw [Tap.plane] at y
  exact y

theorem send (h : Edge z j .b i) (u : Strip z (j-1194) 1194 q)
    (e : verify i k q c=true) :
    Arrival z (j-1194) 43 (Lane.a.state k) (879+Lane.a.offset k) := by
  have v := e
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at v
  obtain ⟨b,f⟩ := Wheel.layers v.1.1 h.1 u
  obtain ⟨p,w⟩ := track h.2.1 b e
  obtain ⟨l,m⟩ := times i k
  rw [←Ruler.add,l] at p
  refine ⟨?_,p,m⟩
  intro t s
  by_cases a : t<Lane.b.offset i
  · exact f _ a
  have x := w (t-Lane.b.offset i) (by omega)
  rwa [←Ruler.add,show Lane.b.offset i+(t-Lane.b.offset i)=t by omega,
    show 43+Lane.b.offset i+(t-Lane.b.offset i)=43+t by omega] at x

theorem deliver (h : Edge z j .b i) (u : ∀r,r<j → z r=load .ba q j w r)
    (e : verify i k q c=true) :
    Edge (run z 879) (j-315) .a k ∧ ∀r,r<j-315 → run z 879 r=w r := by
  have s : Strip z (j-1194) 1194 q := by
    intro r l
    rw [u _ (by omega),load,if_neg (by omega),show (j-1194+↑r-(j-1194)).toNat=r by omega]
  have v := send h s e
  rw [show j-315=j-1194+↑(879:Nat) by omega]
  refine ⟨Wheel.move v (by decide),Dock.restore (p:=43) ?_ ?_⟩
  · intro r l
    rw [u _ (by omega),load,if_pos (by omega)]
    rfl
  intro t l
  rw [Int.add_sub_cancel]
  exact v.1 t (by omega)

end Rule30.TrackSpool.Quotient.Field.Fork
