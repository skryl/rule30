import Rule30.BobbinRelayRailTwentyThreeResetRow
import Rule30.BobbinRelayRailTwentyThreeWatchWave

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A *single* finite patch works at all distances. The tile data are
arbitrary. The lower delay is in ordinary ticks and the upper bound
is an explicit existence guarantee.
-/

open Watch (accurate expected probe alarm Arrival code state decode)

def bound (k i : Nat) : Nat := 28*k+34*i+36
def duration (k i : Nat) := ArrayBit.period (bound k i)
def limit (k i : Nat) := 46*jump (bound k i)

variable {k i j r t u : Nat} {a : Data}

theorem safe (k r : Nat) (a : Data) (i : Nat) :
    accurate (patch k a r) a i (23*k+186*i) := by
  have e : accurate (patch k a r) a 0 (23*k) := by
    intro s h
    rw [←Watch.correct]
    funext d
    apply light_cone
    intro z _ l
    exact common k a r z (by unfold cut east;omega)
  simpa only [Nat.sub_zero] using
    Watch.extends_to (fun z h => common k a r z (by unfold cut east;omega)) (Nat.zero_le i) e

theorem order (h : i≤j) (w : Arrival (patch k a r) a i u)
    (e : Arrival (patch k a r) a j t) : u+186*(j-i)≤t := by
  have p : 0<u := by
    apply Nat.pos_of_ne_zero
    intro z
    have y := w.hit
    rw [z,safe k r a i _ (by omega),expected,Watch.quiet] at y
    contradiction
  have q : accurate (patch k a r) a i (u-1) := fun z l => w.prior z (by omega)
  have g := Watch.extends_to (fun z l => common k a r z (by unfold cut east;omega)) h q
  apply Nat.le_of_not_gt
  intro l
  have v := e.hit
  rw [g t (by omega),expected,Watch.quiet] at v
  contradiction

theorem returns (k : Nat) (a : Data) (i t m : Nat) :
    probe (patch k a 1281) i (t+duration k i*m)=probe (patch k a 1281) i t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine Eq.trans ?_ ih
    funext d
    have g := dyadic k a (11*bound k i-1) (0-372*↑i-171-↑d.val)
      (by unfold bound cut east;omega) (by unfold cut east;omega)
    rw [Nat.sub_add_cancel (by unfold bound;omega : 1≤11*bound k i)] at g
    have q := g (t+duration k i*m)
    unfold RayPeriod.ray at q
    unfold Watch.probe Watch.seen
    simp only [duration,ArrayBit.period] at q ⊢
    exact q

theorem first (k : Nat) (a : Data) (i : Nat) :
    ∃t,23*k+186*i<t ∧ t≤limit k i ∧ Arrival (patch k a 1281) a i t ∧
      ∀m,alarm (probe (patch k a 1281) i (t+duration k i*m))=true := by
  let x := patch k a 1281
  have g : 2≤limit k i := by
    have z := jump_eq (bound k i)
    unfold limit;omega
  have e : probe x i (limit k i)=probe x i 2 := by
    rw [limit,show 46*jump (bound k i)=2+duration k i*44 by
      have h := jump_eq (bound k i);unfold duration;omega]
    exact returns k a i 2 44
  have d : ∃v≤limit k i,probe x i v≠expected a i v := by
    by_cases q : probe x i 2=expected a i 2
    · refine ⟨_,Nat.le_refl _,?_⟩
      intro u
      have eq := congrArg Watch.decode (u.symm.trans (e.trans q))
      rw [expected,expected,Watch.decodes,Watch.decodes] at eq
      have w := congrArg (fun z : Watch.State => z.2.val) eq
      change 46*jump (bound k i)%23=2 at w
      omega
    exact ⟨2,g,q⟩
  obtain ⟨v,l,diff⟩ := d
  obtain ⟨t,lo,hi,h,b,y⟩ := Watch.depart (safe k 1281 a i) diff
  exact ⟨t,lo,Nat.le_trans hi l,⟨h,b,y⟩,
    fun m => (congrArg alarm (returns k a i t m)).trans h⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
