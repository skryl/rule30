import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchMeet

/-!
At every launch the physical cell decides whether the state is terminal. Every live arrival retains the program and the growing register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Catch
open Flow.Paths (join)

open Wake.Dial.Signal (Tagged)
variable {M : Machine} {G i : Nat} {x : Row} {p : Point}

def Live (x : Row) (M : Machine) (G i : Nat) :=
  0<i ∧ Tagged M i ∧ x 408=(i%2 != 0) ∧
    (i%2=0 → ∃y,repeatable y M G i ∧ x=shore y G)

theorem start (h : Room M G) (g : Growing M) (f : repeatable x M G i)
    (u : 0<i) (t : Tagged M i) (a : i%2=0) :
    Live (shore x G) M G i := by
  have e : shifted M G 0=bank M G := by
    funext k
    simp [shifted,Flow.after,Balanced.base]
  have w : Tag.Return.Fresh x (shifted M G 0) (M.d*i) := by rw [e];exact f
  refine ⟨u,t,?_,fun _ => ⟨x,f,rfl⟩⟩
  rw [atCell,lamp h g w,Nat.zero_mod,a]

theorem terminal (f : Live x M G i) : x 408=true ↔ M.done i := by
  have t : M.done i ↔ i%2=1 := f.2.1 0
  rw [f.2.2.1,bne_iff_ne,t]
  omega

theorem meeting (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : Live x M G i) (l : x 408=false) :
    Data x G M.d p ∧ Clock x G M.d p ↔ p=next M G i := by
  have a : ¬M.done i := fun e => Bool.false_ne_true (l.symm.trans ((terminal f).mpr e))
  rw [f.2.2.1,bne_eq_false_iff_eq] at l
  obtain ⟨y,t,rfl⟩ := f.2.2.2 l
  exact position h g s v t f.1 a

theorem resumed (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : Live x M G i) (l : x 408=false) (r : Data x G M.d p) (q : Clock x G M.d p) :
    0<p.1 ∧ Live (Flow.Relay.move x p) M G (M.next i) := by
  have a : ¬M.done i := fun e => Bool.false_ne_true (l.symm.trans ((terminal f).mpr e))
  rw [f.2.2.1,bne_eq_false_iff_eq] at l
  obtain ⟨y,t,rfl⟩ := f.2.2.2 l
  obtain ⟨b,e,n⟩ := later h g s v t f.1 a r q
  exact ⟨b,Nat.zero_lt_of_lt (Spine.rising g a).1,fun k => f.2.1 (k+1),e,
    fun w => ⟨_,n w,moves ..⟩⟩

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
