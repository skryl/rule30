import Rule30.HiddenFollowUnaryParity
import Rule30.HiddenFollowUnaryCheck

/-!
The complete uniform register theorem. Each unary instruction
is executed by ordinary Rule 30 on the same fixed schedule.
No assignment is used in the orbit, parity, or oscillator proofs.
-/
namespace Rule30.HiddenFollow.Phase.Unary

theorem certified : Certified := fun a d => ⟨chart a d,verified a d⟩

theorem orbit (a b c : Bool) (v : Program) :
    let x := load a b c v
    x 13=a ∧ x (-133)=b ∧ x (-400)=c ∧
    run x 155 0=(a || b) ∧ run x 375 0=(run x 155 0 && c) ∧
    ∀ n, run x (time n) (site n)=eval v (!run x 375 0) n := by
  have h := Bridge.upper (loaded a b c v).1
  obtain ⟨u,w,z⟩ := Loop.Refire.Station.inputs h
  obtain ⟨g,k⟩ := Loop.Refire.Station.station h
  refine ⟨u,w,z,g,k,fun n => ?_⟩
  rw [k,g]
  exact (certified.register a b c v n).raw

theorem transition (a b c : Bool) (v : Program) (n : Nat) :
    let x := load a b c v
    run x (time (n+1)) (site (n+1))=(v n).apply (run x (time n) (site n)) := by
  have h := (orbit a b c v).2.2.2.2.2
  dsimp only
  rw [h,h,eval]

theorem parity_orbit (a b c : Bool) (u : Nat → Bool) (n : Nat) :
    let x := load a b c (toggle u)
    run x (time n) (site n)=((!run x 375 0) ^^ parity u n) := by
  dsimp only
  rw [(orbit a b c (toggle u)).2.2.2.2.2,xor]

theorem oscillator (a b c : Bool) (n : Nat) :
    let x := load a b c (fun _ => .invert)
    run x (time (n+1)) (site (n+1))=(!run x (time n) (site n)) :=
  transition a b c (fun _ => .invert) n

theorem retain (a b c : Bool) (u : List Op) (m : Nat) :
    let x := load a b c (finite u)
    run x (time (u.length+m)) (site (u.length+m))=run x (time u.length) (site u.length) := by
  have h := (orbit a b c (finite u)).2.2.2.2.2
  dsimp only
  rw [h,h,after]

/-- A one-cell intervention checks that the current reading itself
controls the response to all remaining instructions. -/
theorem causal (a b c d : Bool) (v : Program) (n m : Nat) :
    let x := load a b c v
    let y := HiddenTile.Relay.put (run x (time n)) (site n) d
    run y (3742*m) (site (n+m))=eval (skip v n) d m :=
  certified.test a b c d v n m

end Rule30.HiddenFollow.Phase.Unary
