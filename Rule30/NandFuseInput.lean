import Rule30.NandFuseWhole

/-!
A separate test at the older preloads. Both controls are physically
inverted, independently of any simultaneous change to the target.
The first target mask at this tick is carried by nearby cells.
-/
namespace Rule30.NandFuse.Array.Triples
open Packet Plan.Packed Pulse
open Forward.Cert (edit edited)

def pre (v u : Three) : Three := ⟨u.p ^^ !v.q,!u.q,!u.r⟩

private def edited3 (w : Nat) (u : Three) := edit (edit (edit w 0 u.p) 3 u.q) 4 u.r

private theorem inputs (v u : Three) :
    raw (evolve (edited3 (row286 v >>> 94) u) 1) = pre v u := by
  rcases v with ⟨a,b,c⟩
  rcases u with ⟨d,e,f⟩
  decide +revert +kernel

theorem precursor {s : Row} {v : Three} {a : Int}
    (h : Has s a 11 (row286 v >>> 94)) (u : Three) :
    view (cell (plant s a u) 1) a = pre v u := by
  have e := (edited (edited (edited h 0 u.p) 3 u.q) 4 u.r).after (m:=5) 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  have w : Has (cell (plant s a u) 1) a 5 (evolve (edited3 (row286 v >>> 94) u) 1) := by
    intro j hj
    rw [cell,show a+↑j+↑(1:Nat)=a+↑(1:Nat)+↑j by omega]
    exact e j hj
  exact (extract w (by decide)).symm.trans (inputs v u)

theorem preloads (f v : Program) {i n : Nat} (hi : i ≤ n) (phase : Nat) :
    let s := cell (tape n f) (date n phase+286)
    let u := scatter s (-11) v n
    let a := site (slot i)
    view s a = f i ∧ view u a = v i ∧ view (cell u 1) a = pre (f i) (v i) := by
  intro s u a
  have eq : code n f (slot i) = f i := by
    rw [code,encode,if_pos (Nat.lt_succ_of_le (slot_le hi)),
      show slot i/3=key i by unfold slot stage;omega,found]
  have h : Has s a 11 (row286 (f i) >>> 94) := by
    have q := before (code n f) (slot i)
    rw [eq] at q
    intro j hj
    exact (q j hj).trans ((common (blank (code n f)) hi phase 286) _
      (by unfold site;omega)).symm
  have near (j : Int) (lo : a ≤ j) (up : j ≤ a+4) :
      cell u 1 j = cell (plant s a (v i)) 1 j := by
    apply light_cone
    intro k kl ku
    exact close (d:=-11) hi _ (by unfold a site at lo; unfold address;omega)
      (by unfold a site at up; unfold address;omega) _
  refine ⟨(together f hi phase).before,written_at (d:=-11) hi v,?_⟩
  unfold view
  rw [near _ (by omega) (by omega),near _ (by omega) (by omega),near _ (by omega) (by omega)]
  exact precursor h (v i)

end Rule30.NandFuse.Array.Triples
