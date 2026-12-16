import Rule30.CouplerDartDrift

/-! The actual common launch has a localized lower bit regardless of
the two ranks' separation. This follows backwards from the western stock
at contact and the cleared lane on the unedited run. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition

namespace Ribbon

open Dart (west even Band)

theorem heldAt {x : Row} {d : Int} {g : Nat} {a b : Bool}
    (h : Ready x d g a b) (p : 1<g) : Held x (d+west g) (even g) false b := by
  have q := h.1
  rw [Dart.stock,if_neg (by omega)] at q
  have lo : 28≤west g := by rw [Dart.west,if_neg (by omega)];omega
  have fixed (j : Nat) (l : 1+↑j<west g) : x (d+1+↑j)=(0x04fc14be:Nat).testBit j := by
    rw [q _ (by omega),Queue.Tower.Sentry.Canal.upper]
  have u : x (d+26)=false := by
    rw [show d+26=d+1+↑(25:Nat) by omega,fixed _ (by omega)];decide
  have v : x (d+27)=true := by
    rw [show d+27=d+1+↑(26:Nat) by omega,fixed _ (by omega)];decide
  refine ⟨h.2.2.1,?_⟩
  cases e : even g
  · have w : west g=28 := by rw [Dart.west,if_neg (by omega),e];rfl
    rw [w,show d+28-1=d+27 by omega,show d+28-2=d+26 by omega,v,u]
    exact ⟨rfl,rfl,by simp⟩
  have w : west g=29 := by rw [Dart.west,if_neg (by omega),e];rfl
  have z : x (d+28)=false := by
    rw [show d+28=d+1+↑(27:Nat) by omega,fixed _ (by omega)];decide
  rw [w,show d+29-1=d+28 by omega,show d+29-2=d+27 by omega,
    show d+29-3=d+26 by omega,z,v,u]
  exact ⟨rfl,rfl,fun _ => rfl⟩

private theorem interior {x : Row} {l d : Int} {a b : Bool} (h : Band x l d a b)
    (t : Nat) (i : Int) (u : l+↑t<i) (v : i+↑t<d) : run x t i=false := by
  induction t generalizing i with
  | zero => exact h.2.2 i (by omega) (by omega)
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      ih _ (by omega) (by omega)];rfl

theorem carryBack {x y : Row} {l : Int} {e : Bool} {h : Nat}
    (z : East x y l)
    (g : ∀t<h,Clear (run x t) (l+↑t))
    (f : Twin (run x h) (run y h) (l+↑h) e false) (t : Nat) (u : t≤h) :
    Twin (run x t) (run y t) (l+↑t) e (cycle false (h-t)) := by
  suffices ∀r t : Nat, t+r=h → Twin (run x t) (run y t) (l+↑t) e (cycle false r) from
    this _ _ (by omega)
  intro r
  induction r with
  | zero =>
    intro j w
    rw [show j=h by omega]
    simpa [cycle] using f
  | succ r ih =>
    intro j w
    have s := ih (j+1) (by omega)
    rw [run,run,Int.natCast_succ,←Int.add_assoc] at s
    apply prior _ (g _ (by omega)) (z.later j)
    rw [cycle_step,Bool.not_not]
    exact s

variable (s : Socket) (a b : Bool)

theorem laneBand :
    Band (target s a b) (s.lower true) (s.upper true) a b := by
  refine ⟨(pins s a b).1,(pins s a b).2,?_⟩
  intro i v z
  have p : 0-↑(distance s.c true)<s.base true+i := by
    unfold Dart.Socket.lower Dart.Socket.upper Dart.Socket.g at v;omega
  rw [target,s.departureAt,Copper.place]
  exact (Dart.departure s.c true b a).2.2 _ p (by unfold Dart.Socket.upper at z;omega)

theorem shield (p : 1<s.g true) (t : Nat) (u : t≤flight (s.g true)) :
    Twin (run (seed s a false) (s.time+t)) (run (seed s a true) (s.time+t))
      (s.lower true+↑t) (even (s.g true)) (cycle false (flight (s.g true)-t)) := by
  rw [run_add,run_add,installed,installed]
  have hi : East (target s a false) (target s a true) (s.lower true) :=
    aboveLower s a false true
  apply carryBack hi _ _ t u
  · intro j v
    have g := laneBand s a false
    have w : s.lower true+↑j+2+↑j<s.upper true := by
      unfold flight at v
      unfold Dart.Socket.lower
      omega
    exact ⟨interior g _ _ (by omega) (by omega),interior g _ _ (by omega) w⟩
  refine ⟨?_,?_,?_,hi.later _⟩
  all_goals
    have f : s.lower true+↑(flight (s.g true))=41*↑s.links+west (s.g true) := by
      have := (placement (s.positive true)).2
      unfold Dart.Socket.lower Dart.Socket.upper Dart.Socket.base;omega
  · rw [←installed,←run_add,←Dart.Socket.contact,f]
    exact heldAt (mounted s a false) p
  · rw [←installed,←run_add,←Dart.Socket.contact,f]
    exact heldAt (mounted s a true) p
  rw [←installed,←installed,←run_add,←run_add,←Dart.Socket.contact,f]
  intro i l
  unfold endSite at l
  rw [(mounted s a false).1 i (by omega),(mounted s a true).1 i (by omega)]

end Ribbon
end Rule30.Coupler.FixedPair
