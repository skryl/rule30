import Rule30.Quad.GliderPulseCuts

/-! The same 11 probe, entered at either of two times separated by
46 ticks, presents a self-delimiting bit at a fixed absolute site. -/
namespace Rule30.Quad.Glider.Pulse
open Packet Ruler
open Tally (entry spot)

def distance (q : Bool) := if q then 1983 else 2029
def wait (q : Bool) := if q then 1775 else 1640
def incoming (q : Bool) := if q then 3910 else 3864
def offset (q : Bool) := if q then 5685 else 5504

private def Slice (x : Row) (t : Nat) (j : Int) (d n : Nat) :=
  Has (frame x (t+d)) j n (evolve raw d)

variable {x : Row} {t d n p r s u w : Nat} {j : Int}

private theorem Slice.more (a : Slice x t j d n)
    (h : Table.Reach (spot probe d n) (spot probe u w)) (e : d≤u) :
    Slice x t j u w := by
  have z := (h a).2
  rw [←add,show t+d+((spot probe u w).tick-(spot probe d n).tick)=t+u by
    simp only [spot];omega] at z
  exact z

private theorem Slice.extend (a : Slice x t j d n) (b : Visible x t j raw p s)
    (l : d≤s) (h : p+r≤2*d+n) (z : r≤p+1) : Visible x t j raw p r :=
  b.more a l h z

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem read (h : Tally.Input (frame x t) j true true)
    (q : Bool) (loc : j+↑(distance q)+↑t= -1757) :
    shows x (t+wait q) q ∧ between x t (t+wait q) := by
  have u : 1983≤distance q ∧ distance q≤2029 := by cases q <;> decide
  have a : Slice x t j 0 2562 := h
  have f := h.first
  rw [←add] at f
  have h112 : Slice x t j 112 2410 := f
  have h352 := h112.more probe352 (by decide)
  have u1 := h.high
  rw [←add] at u1
  have h650 : Slice x t j 650 1709 := u1
  have u2 := h.middle
  rw [←add] at u2
  have h890 : Slice x t j 890 1394 := u2
  have h1081 := h890.more Tally.write3Pass (by decide)
  have h1278 := h1081.more probe1278 (by decide)
  have h1409 := h1278.more probe1409 (by decide)
  have h1502 := h1409.more probe1502 (by decide)
  have h1569 := h1502.more probe1569 (by decide)
  have h1615 := h1569.more probe1615 (by decide)
  have v352 := a.extend (r:=352) (p:=distance q) Visible.start (by decide) (by omega) (by omega)
  have v650 := h352.extend (r:=650) v352 (by decide) (by omega) (by omega)
  have v890 := h650.extend (r:=890) v650 (by decide) (by omega) (by omega)
  have v1081 := h890.extend (r:=1081) v890 (by decide) (by omega) (by omega)
  have v1278 := h1081.extend (r:=1278) v1081 (by decide) (by omega) (by omega)
  have v1409 := h1278.extend (r:=1409) v1278 (by decide) (by omega) (by omega)
  have v1502 := h1409.extend (r:=1502) v1409 (by decide) (by omega) (by omega)
  have v1569 := h1502.extend (r:=1569) v1502 (by decide) (by omega) (by omega)
  have v1615 := h1569.extend (r:=1615) v1569 (by decide) (by omega) (by omega)
  cases q
  · exact (h1615.extend (r:=1640+13) v1615 (by decide) (by decide) (by decide)).read loc
      (by decide) early
  have h1697 := h1615.more probe1697 (by decide)
  have h1756 := h1697.more probe1756 (by decide)
  have v1697 := h1615.extend (r:=1697) v1615 (by decide) (by decide) (by decide)
  have v1756 := h1697.extend (r:=1756) v1697 (by decide) (by decide) (by decide)
  exact (h1756.extend (r:=1775+13) v1756 (by decide) (by decide) (by decide)).read loc
    (by decide) late

end Rule30.Quad.Glider.Pulse
