import Rule30.Crossing.EchoEdit
import Rule30.Crossing.EchoWord

/-!
The ordinary and edited trajectories both have an unbounded array of
addresses. Three common rows display every preload, every first write
and every second result. The initialized word affects every late result.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
open Packet Plan.Packed Routing Strip
open Switch (Pair)

variable {x : Row} {c b : Bool} {r n i : Nat}

def Displays (x : Row) (r n i : Nat) (c b : Bool) :=
    Switch.bank (lane x r n i 2) true true ∧
    Switch.bank (lane x r n i 15) (!c) c ∧
    pair (lane x r n i 20) (!(c && (b ^^ c))) (b ^^ c)

theorem even_address (r j : Nat) : 2 ∣ address r j := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    rw [address]
    exact Nat.dvd_add ih (Nat.pow_dvd_pow 2 (show 1≤span r (address r j) by unfold span;omega))

theorem growing (h : Ready x c b) (u : Upper x r) (le : i ≤ n) :
    Displays x r n i c b := by
  have p := Dock.growing h.ordinary u le
  have e := (h.all (address r i+1)).late
  obtain ⟨j,z⟩ := even_address r i
  have a : track c b (address r i+1) = (b ^^ c) := by rw [z,odd]
  have q : second (shift x (address r i+1)) = lane x r i i 20 := by
    rw [second,shift,Connect.local_eq,←combine,lane,Nat.mul_succ]
    rfl
  rw [a,q] at e
  refine ⟨p.1,p.2,?_⟩
  rw [pair,simultaneous u le _ _ (by decide),simultaneous u le _ _ (by decide)]
  exact e

private theorem ahead {x : Row} {a : Int} (h : ∀ i : Int, a < i → x i = false)
    (t : Nat) (i : Int) (hi : a<i) : front x t i = false := by
  have q := Cascade.ahead x a h t (a-i) (by omega)
  rw [Cascade.frame,show a+↑t-(a-i)=i+↑t by omega] at q
  exact q

theorem upper3 (u : Upper x r) : Upper (shift x 3) (r+1) := by
  intro j hj
  rw [shift,atSite]
  exact ahead u _ _ (by omega)

theorem upper2 (u : Upper x r) (l s : Bool) :
    Upper (terminal.turn (advance x l s)) (r+1) := by
  have m : ∀ j : Int, 5+80*(r:Int)<j → edit x l s j=false := by
    intro j hj
    simp [edit,Double.change,Switch.tap,second,ahead u 5 j hj,
      show j ≠ 4 by omega,show j ≠ 0 by omega]
  intro j hj
  rw [Connect.turn_eq,advance,Connect.local_eq,←combine,atSite,atSite]
  apply ahead m
  change 5+80*(r:Int) < -24+(-(24:Int)+j)
  omega

theorem initial_upper (c v : Bool) (ps : List Pair) : Upper (seed c v ps) 0 := by
  intro j hj
  exact (fixed_tails c v ps).2 j (by omega)

theorem archive (c v : Bool) (ps : List Pair) (le : i ≤ n) :
    let k := (padded (layout ps)).length
    let y := shift (stage (seed c v (layout ps)) k) 3
    Displays y (k+1) n i c (parity v ps) := by
  have q := (initial_upper c v (layout ps)).stage (padded (layout ps)).length
  rw [Nat.zero_add] at q
  exact growing (normal c v ps) (upper3 q) le

theorem first_flip (c v a b : Bool) (ps : List Pair) (m : Bool) (le : i ≤ n) :
    let k := (padded (job a b ps)).length
    let x := seed c v (job a b ps)
    let y := shift (stage (out x clean (false,m)) (k-1)) 3
    Displays y (k+1) n i c (parity (v ^^ m ^^ b) ps) := by
  let k := (padded (job a b ps)).length
  have u := (altered_upper (initial_upper c v (job a b ps)) m).stage (k-1)
  have pos : 0 < k := by
    unfold k padded job
    rw [List.length_append,Waves.length,List.length_cons]
    omega
  rw [show 1+(k-1)=k by omega] at u
  exact growing (changed c v a b ps m) (upper3 u) le

/-- Updating both cells in a single late result. No further edits
are made. The next array of growing snapshots reflects the update. -/
theorem late_flip (h : Ready x c b) (u : Upper x r) (l s : Bool) (le : i ≤ n) :
    Displays (terminal.turn (advance x l s)) (r+1) n i c (b ^^ l ^^ (!c && s)) := by
  have q := h.permanent l s 0
  rw [shift_zero] at q
  exact growing q (upper2 u l s) le

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
