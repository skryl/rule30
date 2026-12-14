import Rule30.MiniToffoli

/-!
The first 642 writes still link normally on every combination of the
three raw input sites. The two new inputs are farther left than all
of these writes.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right EqualTo)

theorem fixed (x h d : Bool) : EqualTo (loaded x h d) (right stock 9) (-25737) := by
  intro i hi
  rw [spelling,Forward.put,if_neg (by omega),Forward.put,if_neg (by omega),
    Forward.put,if_neg (by omega),witness]
  exact Spatial.cone (fun _ _ => agrees _ (by omega))

private theorem track {x h d y : Bool} {t s : Nat} {i j : Int}
    (a : run (row (pre x) true) t i = y) (e : t=9+s) (p : i=j+t) (lo : -25696<j) :
    right (loaded x h d) s j = y := by
  rw [loaded,off (by omega),pair,off lo,source,← Ground.add,← e,Ground.right,board,← p]
  exact a

theorem corridor (x h d : Bool) (k : Nat) (lt : k<642) :
    right (loaded x h d) (28*k+1) (-16-40*k) = eval (pre x) true (k+1) ∧
    right (loaded x h d) (28*k+19) (-42-40*k) = eval (pre x) true (k+1) := by
  have a := events (pre x) true k
  exact ⟨track a.written (by omega) (by omega) (by omega),
    track a.linked (by omega) (by omega) (by omega)⟩

theorem first_link (x h d : Bool) :
    right (loaded x h d) 1 (-16) = !x ∧ right (loaded x h d) 19 (-42) = !x := by
  have e := corridor x h d 0 (by decide)
  rw [first_marker] at e
  exact e

theorem last_link (x h d : Bool) :
    right (loaded x h d) 17949 (-25656) = x ∧ right (loaded x h d) 17967 (-25682) = x := by
  have e := corridor x h d 641 (by decide)
  rw [input] at e
  exact e

end Rule30.Diagonal.Packets.Mini.Contact
