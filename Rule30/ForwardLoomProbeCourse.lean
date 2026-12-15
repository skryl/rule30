import Rule30.ForwardLoomProbeRail

/-! Every other input sets one zero on a westward diagonal.
The interleaved inputs keep site zero high at the other times. -/
namespace Rule30.ForwardLoom.Probe
open Watched (tick)
open Watched.Control
open Seam (East)

theorem aligned (x r : Nat) {p : Rail} (e : p 0=atSite x r) :
    run (build p x) r r=false := by
  have a : East (build p x) (build (fun _ => false) x) 0 := by
    intro i l
    rw [build,build,if_neg (by omega),if_neg (by omega)]
  have t := (a.flight r).2
  rw [Int.zero_add,center,center,e] at t
  change run (build p x) r r=atSite x r ↔ atSite x r=false at t
  cases a : atSite x r <;> rw [a] at t
  · exact t.mpr rfl
  exact Bool.eq_false_iff.mpr (mt t.mp (by decide))

def Cleared (x : Row) (r : Nat) := ∀j≤r,run x (r+j) (↑r-↑j)=false

theorem clears (r x : Nat) (p : Rail) :
    Cleared (board (course r x) x p) r := by
  induction r generalizing x with
  | zero =>
    intro j l
    rw [show j=0 by omega]
    rfl
  | succ r ih =>
    let c := atSite x (r+1)
    intro j l
    cases j with
    | zero =>
      rw [Nat.add_zero,Int.natCast_zero,Int.sub_zero,board]
      exact aligned _ _ (by rw [course];rfl)
    | succ j =>
      rw [show r+1+(j+1)=1+1+(r+j) by omega,
        show (↑(r+1:Nat):Int)-↑(j+1:Nat)=↑r-↑j by omega,
        run_add,run_add _ 1,course,next,next]
      exact ih _ _ (by omega)

theorem high (r x : Nat) (p : Rail) :
    ∀j<r,run (board (course r x) x p) (2*j+1) 0=true := by
  induction r generalizing x with
  | zero => intro j l;omega
  | succ r ih =>
    intro j l
    rw [course]
    cases j with
    | zero => rw [show 2*0+1=1 by decide,next,first]
    | succ j =>
      rw [show 2*(j+1)+1=1+1+(2*j+1) by omega,run_add,run_add _ 1,next,next]
      exact ih _ _ (by omega)

end Rule30.ForwardLoom.Probe
