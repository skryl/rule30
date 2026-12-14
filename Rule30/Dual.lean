import Rule30.DualPanel

/-!
Two physical command cells are consumed and written anew at every
stage. Every map on two bits takes one packet, with fixed stride and
fixed observation times. See DUAL.md.
-/
namespace Rule30.Twin.Dual
open RingScan

/-- A finite program with a fixed repeating tail, in physical sites. -/
theorem machine (z : Stock) (f : List Bool → Job) (w : List Bool) (k : Nat) :
    let j := f w
    let x := (z.encoding f).row w
    let point (n i : Nat) := run x (tick 0 n) ((tick 0 n:Int)-↑i)
    let state (n : Nat) := Pair.mk (point n (address n+12)) (point n (address n+32))
    state k=eval (jobs j.ops) j.init k ∧
    state (k+1)=jobs j.ops k (state k) ∧
    (j.ops.length≤k → state (k+1)=⟨(state k).b,!((state k).a && (state k).b)⟩) := by
  dsimp only
  rw [z.row_eq]
  let p := jobs (f w).ops
  let s := (f w).init
  have a (n i : Nat) : run (build (f w).ops s) (tick 0 n) (↑(tick 0 n)-↑i)=
      view p s 0 n i := (physical _ _ _ _ _).symm
  rw [a,a,a,a]
  exact ⟨value _ _ _ _,update _ _ _ _,rolling _ _ _ _⟩

end Rule30.Twin.Dual
