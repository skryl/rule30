import Rule30.TwinRelayDelay

/-!
An infinite stream of Boolean gates at increasing physical dates.
The command written after one instruction is the independently
replaceable input of the next. For finite lists the subsequent
program and the physical tails are fixed. See TWIN_RELAY.md.
-/
namespace Rule30.Twin.Loop
open RingScan

/-- Statement in physical rows for the common finite-list encoding. -/
theorem machine (s : Stock) (f : List Bool → Job) (w : List Bool) (k : Nat) :
    let j := f w
    let v := foldGates (play j.ops) j.init
    let row := (s.encoding f).row w
    let x (n i : Nat) := run row (tick n) ((tick n:Int)-↑i)
    x k (address k)=(!v k) ∧
    x (k+1) (address k+45)=v (k+1) ∧
    x (k+1) (address (k+1))=(!x (k+1) (address k+45)) := by
  dsimp only
  rw [s.row_eq]
  let p := play (f w).ops
  let a := (f w).init
  have e (n i : Nat) : run (build (f w).ops a) (tick n) (↑(tick n)-↑i)=
      view (compile p) a n i := (actual _ _ _ _).symm
  rw [e,e,e]
  exact gates p a k

end Rule30.Twin.Loop
