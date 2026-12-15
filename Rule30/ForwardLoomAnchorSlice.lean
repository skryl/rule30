import Rule30.ForwardLoomAnchorPlacement

/-! Recover the complete incoming half of the original Toll
installation. Only the width of the literal field enters the cuts. -/
namespace Rule30.ForwardLoom.Anchor
open HiddenTile
open Ruler (frame)
open Toll (plan)

theorem matchAt (x y : Row) (j k : Int) (w : Toll.Bits) {i : Int} (h : i<957) :
    Weave.place x j (Toll.line w) (i+j)=Weave.place y k (Toll.line w) (i+k) := by
  rw [Weave.place,Weave.place,if_pos (by omega : i+j<j+957),if_pos (by omega : i+k<k+957),
    show j-1-(i+j)=k-1-(i+k) by omega,show i+j-j=i+k-k by omega]
  by_cases l : i<0
  · rw [if_pos (by omega),if_pos (by omega)]
  rw [if_neg (by omega),if_neg (by omega)]

private theorem matchSlot (x y : Row) (j k : Int) (w : Toll.Bits) {i l : Int}
    (h : i<j+957) (g : i-j=l-k) :
    Weave.place x j (Toll.line w) i=Weave.place y k (Toll.line w) l := by
  have e := matchAt x y j k w (i:=i-j) (by omega)
  rwa [Int.sub_add_cancel,show i-j+k=l by omega] at e

private theorem atWire (p : Toll.Port) {i : Int} (h : p.r.lower-↑p.t≤i) :
    frame p.base p.t i=Weave.place (run p.feed p.t) p.r.head (Toll.line p.r.w) (i+↑p.t) := by
  rw [frame,p.prepared.1,Toll.Relay.panel,if_neg (by omega)]

variable {d : Nat} {u v : Toll.Bits} (h : Sieve.Fits d u v) (b : Bool)

theorem segment {i : Int} (a : port d-↑(Toll.clock d)≤i) (g : i<cut d) :
    frame (east d u v b) (plan h b).t i=frame (plan h b).base (plan h b).t i := by
  have f := output h b
  have e := origin h b
  rw [Toll.Relay.tap] at e
  rw [fixed h b,atWire _ (by omega),frame,wire,
    (mounted _ _ _ _).2 _ (by omega),stencil,show (plan h b).r.w=Toll.script d u v by dsimp only [plan]]
  apply matchSlot <;> omega

theorem high : ∀ i≥port d-↑(Toll.clock d),east d u v b i=(plan h b).base i := by
  intro i hi
  apply determined (t:=(plan h b).t) (upper h b)
  intro j hj
  by_cases e : j<cut d
  · exact segment h b (by omega) e
  exact Ruler.same (upper h b) _ _ (by omega)

theorem low : ∀ i<port d,run (plan h b).base (Toll.clock d) i=west u v i := by
  intro i hi
  have l : i<Sieve.Gate.pin (plan h b).vs.length := by
    rw [show (plan h b).vs=Mirror.masks u v from rfl,Sieve.count h];exact hi
  rw [←Toll.atJoin h b,(plan h b).admitted.1 i l,Sieve.Gate.lower _ (fun _ => false) _ l]
  rfl

theorem equal : base d u v b=(plan h b).base := by
  apply mounted_eq _ (low h b)
  exact fun i hi => (high h b i hi).symm

theorem installed : physical d u v b=Toll.physical h b := by
  rw [physical,equal h b,Toll.physical,Toll.Port.physical,Toll.Port.site,Toll.atDate]

end Rule30.ForwardLoom.Anchor
