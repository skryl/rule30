import Rule30.TagRelayApexLag
import Rule30.HiddenTileHollySixteenPeriod

/-! A periodic sequence of arbitrary stationary commands has one pair of periodic exteriors for every initial phase. This is an existence bound for the western period. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

namespace Echo
open Stream (Program clock)
open HiddenTile.Holly.Home.Sixteen (place limit repeating install installedPatch placed)
open HiddenTile.Fir (view)

variable {p : Program} {m : Nat}

theorem Repeats.bounded (h : Repeats p m) (hm : 0<m) (choose : List Bool → Nibble) :
    ∃a d,∃l : 0<d,a+d≤limit (clock p m) (clock p m) ∧
      ∀w,Ready ((install (Stream.tape p 0) choose a d l).row w) (Stream.tape p 0) (choose w) := by
  have s := h.ready (i:=0) (placed _ _)
  have u : 0<clock p m := by
    rw [Stream.clock_eq]
    have := Stream.size_ge p 0 m
    omega
  obtain ⟨a,d,l,b,e⟩ := repeating (t:=clock p m) (d:=clock p m) (i:=0)
    (y:=Stream.tape p 0) u (by omega) (by
      intro j r
      rw [view,Int.sub_self,Int.zero_add]
      exact s.base j r)
  exact ⟨a,d,l,b,installedPatch _ l e⟩

theorem Repeats.encoding (h : Repeats p m) (hm : 0<m) (choose : List Bool → Nibble) :
    ∃e : Encoding,∀w,Ready (e.row w) (Stream.tape p 0) (choose w) := by
  obtain ⟨a,d,l,_,r⟩ := h.bounded hm choose
  exact ⟨install (Stream.tape p 0) choose a d l,r⟩

end Echo


end Rule30.TagRelay.Apex
