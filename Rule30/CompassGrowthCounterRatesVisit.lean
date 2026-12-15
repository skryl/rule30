import Rule30.CompassGrowthCounterRatesSim

/-!
A visit begins when the X transfer's current amount is n and Y is
empty. Its physical selector directly determines the new Y amount.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

theorem concat (ps qs : List Pins) (b : Bool) : eval (ps++qs) b=eval qs (eval ps b) := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,eval,eval,ih]

structure Visit (x y : Nat) (ps : List Pins) (n : Nat) : Prop where
  cut : script x y=ps++chain n
  enter : ∀ b, Path (initial x y b) ps (start n (eval ps b))

theorem first (x y : Nat) : Visit x y (boot y) x := by
  refine ⟨rfl,fun b => ?_⟩
  have a : eval (boot y) b=(b ^^ odd y) := (startup b x y).result
  rw [a];exact startup b x y

theorem paid (n : Nat) (b : Bool) (h : 0<n) : eval (leg n) b=(b ^^ odd n) :=
  (divide b n h).result

namespace Visit
variable {x y n : Nat} {ps : List Pins} (r : Visit x y ps n)
include r

theorem following (a : 0<n) : Visit x y (ps++leg n) (n/2) := by
  refine ⟨by rw [r.cut,tail n a,List.append_assoc],fun b => ?_⟩
  rw [concat,paid n _ a]
  exact (r.enter b).append (divide _ n a)

theorem size : count x y=ps.length+(chain n).length := by
  rw [count,r.cut,List.length_append]

theorem arrived (b : Bool) : state x y b ps.length=start n (eval ps b) := (r.enter b).reaches

theorem selected (b : Bool) : wire x y b ps.length=eval ps b := by
  rw [control x y b (by rw [r.size];omega),r.arrived]
  rfl

theorem result (b : Bool) : answer x y b=(eval ps b ^^ parity n) := by
  rw [←computed,r.cut,concat]
  exact (rounds (eval ps b) n).result.trans (final_label _ _)

theorem earned (b : Bool) :
    let v := wire x y b ps.length
    let t := ps.length+(push n).length
    state x y b t=summit n v ∧ wire x y b t=v := by
  have u : (push n).length≤(chain n).length := by
    cases n <;> rw [chain,leg] <;> simp
  have d : state x y b (ps.length+(push n).length)=summit n (eval ps b) := by
    rw [state,Rates.split,(r.enter b).reaches,(full _ _).reaches]
  dsimp only
  rw [r.selected,control _ _ _ (by rw [r.size];omega),d]
  exact ⟨rfl,rfl⟩

theorem choice (b : Bool) (a : 0<n) :
    wire x y b (ps.length+(leg n).length)=(wire x y b ps.length ^^ odd n) := by
  rw [←List.length_append,(r.following a).selected,concat,r.selected,paid n _ a]

end Visit
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
