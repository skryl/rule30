import Rule30.ForwardLoomMedianPort

/-! Generic two-cut assembly for a Toll port. Both inverse
durations and both cuts can be fixed before choosing the tape. -/
namespace Rule30.ForwardLoom.Anchor
open Ruler (frame)
open Toll (Port)

def cold (x : Row) (t : Nat) (k : Int) (w : Toll.Bits) :=
  mount x t (k+↑t) (Weave.place (fun _ => false) (k+↑t-957) (Toll.line w))

def assemble (x : Row) (t : Nat) (k : Int) (w : Toll.Bits) (input : Toll.Bits)
    (u : Nat) (j : Int) (y : Row) :=
  mount (advance (cold x t k w) input) u j y

private theorem place (x y : Row) (j k : Int) (w : Toll.Bits) {i l : Int}
    (h : i<j+957) (g : i-j=l-k) :
    Weave.place x j (Toll.line w) i=Weave.place y k (Toll.line w) l := by
  have e := matchAt x y j k w (i:=i-j) (by omega)
  rwa [Int.sub_add_cancel,show i-j+k=l by omega] at e

variable {x : Row} {t e : Nat} {k : Int} (p : Port)
  (h : e+p.t=t) (g : p.r.tap-↑p.t=k) (f : frame x e=p.feed)

include g f in
theorem coldTop : ∀ i≥k,frame (cold x t k p.r.w) e i=p.base i := by
  intro i hi
  have z : ∀ i≥k,cold x t k p.r.w i=x i := fun i hi => (mounted _ _ _ _).1 _ (by omega)
  rw [Ruler.same z _ _ hi,f]
  exact (p.prepared.2 0 (by omega) i (by omega)).symm

include g h in
theorem coldSlice {i : Int} (a : p.r.lower-↑p.t≤i) (b : i<k) :
    frame (frame (cold x t k p.r.w) e) p.t i=frame p.base p.t i := by
  rw [Toll.Relay.tap] at g
  rw [←Ruler.add,h,frame,cold,(mounted _ _ _ _).2 _ (by omega),
    frame,p.prepared.1,Toll.Relay.panel,if_neg (by omega)]
  apply place <;> omega

include g h f in
theorem coldHigh : ∀ i≥p.r.out-↑p.join,frame (cold x t k p.r.w) e i=p.base i := by
  intro i hi
  apply determined (t:=p.t) (coldTop p g f)
  intro j hj
  by_cases a : j<k
  · exact coldSlice p h g (by unfold Toll.Relay.lower;unfold Port.join at hi;omega) a
  exact Ruler.same (coldTop p g f) _ _ (by omega)

include g h f in
theorem attachment : mount (frame (cold x t k p.r.w) e) p.join p.r.out p.west=p.base := by
  apply mounted_eq (fun i hi => (coldHigh p h g f i hi).symm)
  intro i hi
  rw [p.align] at hi
  rw [p.admitted.1 i hi,Sieve.Gate.lower _ (fun _ => false) _ hi]
  rfl

end Rule30.ForwardLoom.Anchor
