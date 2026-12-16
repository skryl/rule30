import Rule30.CopperAnthemCycles

/-! No spurious triple on the productive 11 input, including before all h duplicate-removal passes finish. -/
namespace Rule30.Copper.Anthem
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

/- The Latch exclusion argument only requires a lower bound on each routed block. -/
section Wide
variable (m : Weave.Machine)
variable (routes : ∀p b,12≤(Weave.middle (m.route p b)).length)
include routes in
theorem middle (s : Weave.State) :
    12*s.2.length≤(Weave.middle (Weave.stream m.compile s)).length := by
  rcases s with ⟨p,w⟩
  change 12*w.length≤(Weave.middle (w.flatMap (m.route p))).length
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,List.flatMap_cons,
      Weave.middle,List.flatMap_append,List.length_append]
    exact Nat.add_le_add (routes p b) ih

private theorem first_wide (s : Weave.State) (h : 2≤s.2.length) :
    16≤(Weave.start m.compile s).tape.length := by
  change 16≤(Weave.input s.2).length
  rw [Weave.length]
  omega

include routes in
theorem quietWide (s : Weave.State)
    (h : ∀k,2≤(m.state s k).2.length) (j : Nat) :
    ¬Triple (Weave.start m.compile s) j := by
  intro r
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    let c := m.compile
    let y := Weave.pivot c s.1 (Weave.stream c s)
    have a : (Weave.start c s).tape.length=8*s.2.length := Weave.length _
    have z : 2≤s.2.length := h 0
    have b : 16≤y.tape.length :=
      Nat.le_trans (by omega : 16≤12*s.2.length) (middle m routes s)
    by_cases t : j<8*s.2.length
    · have f : iterateSource CTS.next (Weave.start c s) (Weave.start c s).tape.length=y :=
        by rw [a];exact Weave.middleAt c s
      exact Triple.split (Triple.first s.2) (Triple.second (Weave.stream c s)) f b (a.symm ▸ t) r
    have u (k : Nat) : 2≤(m.state (m.turn s) k).2.length := by
      have v := h (1+k)
      rw [Weave.Machine.advance] at v
      exact v
    have v := Triple.later (Weave.middleAt c s) (Nat.le_of_not_gt t) r
    have e : iterateSource CTS.next y y.tape.length =
        Weave.start c (m.turn s) := by
      rw [Code.cycle]
      change Code.pass (Weave.pivot _ _ _) = _
      rw [Weave.second]
      exact congrArg (Weave.start c) (m.exactly s)
    by_cases f : j-8*s.2.length<y.tape.length
    · exact Triple.split (Triple.second (Weave.stream c s)) (Triple.first _) e
        (first_wide m _ (u 0)) f v
    exact ih _ (show j-8*s.2.length-y.tape.length<j by omega) _ u (Triple.later e (by omega) v)


end Wide

theorem wide (h j : Nat) : 2≤(M.state (false,word h true true) j).2.length := by
  induction h generalizing j with
  | zero =>
    have a (k : Nat) : M.state (false,word 0 true true) (k+1)=(true,[true,false]) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Weave.Machine.state,ih,fixed]
    cases j with
    | zero => exact (by decide : 2≤5)
    | succ k => rw [a];exact Nat.le_refl _
  | succ h ih =>
    cases j with
    | zero =>
      change 2≤(word (h+1) true true).length
      rw [size];have := pos (h+1);omega
    | succ j =>
      rw [Nat.add_comm j 1,Weave.Machine.advance,
        show M.state (false,word (h+1) true true) 1=(false,word h true true) from halve h true true]
      exact ih _

theorem routes : ∀p b,12≤(Weave.middle (M.route p b)).length := by decide

variable (h : Nat) (x y : Bool)
theorem quiet (g : nand x y=false) (j : Nat) : ¬Triple (root h x y) j := by
  obtain ⟨rfl,rfl⟩ := veto _ _ g
  exact quietWide M routes (false,word h true true) (wide h) j

theorem outcome : (∃j,Triple (root h x y) j) ↔ nand x y=true := by
  constructor
  · rintro ⟨j,e⟩
    by_cases g : nand x y=true
    · exact g
    exact False.elim (quiet _ _ _ (Bool.eq_false_iff.mpr g) j e)
  intro g
  exact ⟨_,(triple h x y g 0).mpr rfl⟩

theorem recurring :
    (∃j,∀i,Triple (root h x y) (j+i) ↔ i%40=0) ↔ nand x y=true := by
  constructor
  · rintro ⟨j,g⟩
    exact (outcome h x y).mp ⟨_,(g 0).mpr rfl⟩
  intro g
  exact ⟨_,triple h x y g⟩

end Rule30.Copper.Anthem
