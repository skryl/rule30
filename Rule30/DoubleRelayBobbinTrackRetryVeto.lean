import Rule30.DoubleRelayBobbinTrackRetryLaunch

/-! Clear one generated high on the positive branch. Every later
attempt from this opening has an actual collision at the deeper tap.
No part of the diagnostic changes an untouched run. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West
open Rotor.Front.Pair.Compass
open Queue (Panel)
open CopperGuard (Knock)
set_option Elab.async false

def vetoTime (q : Panel) (j t l : Nat) := t+q.P*(2^j*(3+8*l))
def vetoSite (q : Panel) (j t l : Nat) := q.tap (j+2)+↑(vetoTime q j t l)

def edit (q : Panel) (x : Row) (j t l : Nat) :=
  Queue.Flare.Copy.flip (run x (vetoTime q j t l)) (vetoSite q j t l)

def changed (q : Panel) (x : Row) (j t l T : Nat) :=
  run (edit q x j t l) (T-vetoTime q j t l)

def view (x : Row) (T : Nat) : Row := fun i => x (i+↑T)

theorem view_run (x : Row) (T n : Nat) (i : Int) :
    run (view x T) n i=run x n (i+↑T) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,show i-1+↑T=i+↑T-1 by omega,
      show i+1+↑T=i+↑T+1 by omega]

theorem view_knock (x : Row) (T n : Nat) (i : Int) :
    Knock (run (view x T) n) i ↔ Knock (run x n) (i+↑T) := by
  simp only [Knock,CopperGuard.FirstRight,←run_add,view_run,show i+1+↑T=i+↑T+1 by omega]

theorem view_pair (x : Row) (T n : Nat) (i : Int) :
    Pair (view x T) i n ↔ Pair x (i+↑T) n := by
  simp only [Pair,Dark,Coupler.Surge.Hit,view_run,show i-1+↑T=i+↑T-1 by omega]

theorem before (q : Panel) (j t l r k : Nat) (a : l≤k) :
    vetoTime q j t l<origin q j r k t := by
  have := Nat.le_mul_of_pos_left (k+1) (Nat.two_pow_pos r)
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (by omega : 3+8*l<8*(2^r*(k+1))-1)
      (Nat.two_pow_pos j)) (q.e.positive q.i)) t

theorem one_site (q : Panel) (x : Row) (j t l : Nat) (i : Int) :
    edit q x j t l i≠run x (vetoTime q j t l) i ↔ i=vetoSite q j t l := by
  simp [edit,Queue.Flare.Copy.flip]

theorem rightmost (q : Panel) (x : Row) (j t l T : Nat) (a : vetoTime q j t l≤T) :
    Rightmost (view (changed q x j t l T) T) (Ruler.frame x T) (q.tap (j+2)) := by
  have e : Rightmost (edit q x j t l) (run x (vetoTime q j t l)) (vetoSite q j t l) := by
    refine ⟨(one_site ..).mpr rfl,fun i u => ?_⟩
    exact Decidable.byContradiction (fun h => (Int.ne_of_gt u) ((one_site ..).mp h))
  have z := e.after (T-vetoTime q j t l)
  rw [←run_add,Nat.add_sub_of_le a,show
    vetoSite q j t l+↑(T-vetoTime q j t l:Nat)=q.tap (j+2)+↑T by unfold vetoSite;omega] at z
  exact ⟨z.1,fun i b => z.2 _ (Int.add_lt_add_right b _)⟩

variable {q : Panel} {j t : Nat} {x : Row}
    (h : Ruler.frame x t=q.deck j [])
include h

theorem generated (l : Nat) :
    run x (vetoTime q j t l) (vetoSite q j t l)=true ∧
    edit q x j t l (vetoSite q j t l)=false := by
  have g := (empty_at q j l).2
  rw [test,←h,Queue.Panel.after,←Ruler.add] at g
  refine ⟨g,?_⟩
  rw [edit,Queue.Flare.Copy.flip,if_pos rfl,show run x (vetoTime q j t l)
    (vetoSite q j t l)=true from g]
  rfl

theorem obstacle (l r k : Nat) (a : l≤k) :
    let T := origin q j r k t
    q.touch (view (changed q x j t l T) T) (j+2) := by
  let T := origin q j r k t
  have z := rightmost q x j t l T (Nat.le_of_lt (before q j t l r k a))
  have g : q.clear (j+3+r) (Ruler.frame x T)=true := by
    rw [fired h];exact clear ..
  obtain ⟨p,b⟩ := (q.blank ..).mp g
  have d : q.tap (j+3+r)<q.tap (j+2) := q.decreasing (by omega)
  have e := q.geometry (j+2)
  refine ⟨(q.blank ..).mpr ⟨(z.2 _ (by omega)).trans p,
    fun i y w => (z.2 i y).trans (b i (by omega) w)⟩,?_⟩
  exact (Bool.eq_not_of_ne z.1).trans (by rw [b _ d (by omega)];rfl)

theorem knock_veto (l r k a : Nat) (z : l≤k) (u : a<q.distance (j+2)/2) :
    let T := origin q j r k t
    ¬Knock (run (changed q x j t l T) a) (Copper.site q (j+2)+↑T) := by
  intro T f
  exact collision q (obstacle h l r k z) u ((view_knock ..).mpr f)

theorem pair_veto (l r k d : Nat) (z : l≤k) (u : q.distance (j+2)≤2*d) :
    let T := origin q j r k t
    ¬Pair (changed q x j t l T) (q.source-↑d+↑T) d := by
  intro T f
  have y := q.geometry (j+2)
  have p := cover ((view_pair _ T d (q.source-↑d)).mpr f).1
    (q.tap (j+2)) (by omega) (by omega)
  exact Bool.false_ne_true (p.symm.trans (obstacle h l r k z).2)

end Rule30.DoubleRelay.Bobbin.Track.Retry.West
