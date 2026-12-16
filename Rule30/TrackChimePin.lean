import Rule30.TrackChimeGate

/-! A visible request line. A sender only has to control the three
data cells while site 160 is low. Bypasses do not request a value. -/
namespace Rule30.TrackChime.Gate
open TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
set_option Elab.async false

def asked (x : Row) (m : Nat) := run x (1048576*m+12572) 160=false

theorem enabled {x y : Row} {i : Nibble} {m : Nat}
    (g : Ready (run x (1048576*m)) (issue y) i) : asked x m ↔ i=5 := by
  have a := (routed (r:=plate) (n:=1041) (y:=y) g (by decide)).first 0 (Nat.zero_le _)
  rw [asked,run_add]
  change point (run x (1048576*m)) 1041 0=false ↔ i=5
  rw [a,decide_eq_false_iff_not]
  exact (by decide +kernel : ∀j,¬0<delay j ↔ j=5) i

end Rule30.TrackChime.Gate
