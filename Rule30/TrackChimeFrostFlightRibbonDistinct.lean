import Rule30.TrackChimeFrostFlightRibbonInput

/-! Two different input patches stay distinct, even if arbitrary
future times and spatial translations are allowed. The rewind uses
left permutivity with blank eastern tails, as in TrackStripeDistinct. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {u v : Word} {t s : Nat} {a : Int}

theorem align (g : ∀i,run (row u) t i=run (row v) s (i+a)) :
    top u+t+a=top v+s ∧ edge u-t+a=edge v-s := by
  have p : edge u-t+a≥ edge v-s := by
    apply Int.le_of_not_gt;intro e
    have := g (edge u-t)
    rw [(left u t).1,(left v s).2 _ e] at this;cases this
  have q : edge v-s-a≥ edge u-t := by
    apply Int.le_of_not_gt;intro e
    have := g (edge v-s-a)
    rw [(left u t).2 _ e,Int.sub_add_cancel,(left v s).1] at this;cases this
  have r : top u+t+a≤top v+s := by
    apply Int.le_of_not_gt;intro e
    have := g (top u+t)
    rw [(right u t).1,(right v s).2 _ e] at this;cases this
  have z : top v+s-a≤top u+t := by
    apply Int.le_of_not_gt;intro e
    have := g (top v+s-a)
    rw [(right u t).2 _ e,Int.sub_add_cancel,(right v s).1] at this;cases this
  omega

theorem rewind (g : ∀i,run (row u) (t+1) i=run (row v) (s+1) (i+a)) :
    ∀i,run (row u) t i=run (row v) s (i+a) := by
  let M : Int := t+s+3+max 0 (-a)
  have bound (w : Word) : top w≤1 := by have := shape w;unfold top;omega
  have gu := bound u
  have gv := bound v
  have f (n : Nat) (i : Int) (z : M≤i+n) :
      run (row u) t i=run (row v) s (i+a) := by
    induction n generalizing i with
    | zero =>
      unfold M at z
      rw [(right u t).2 _ (by omega),(right v s).2 _ (by omega)]
    | succ n ih =>
      have w := g (i+1)
      rw [run,run,Rule30.step,Rule30.step,show i+1-1=i by omega,
        show i+1+a-1=i+a by omega,show i+1+a+1=i+1+1+a by omega,
        ih (i+1) (by omega),ih (i+1+1) (by omega)] at w
      exact (show ∀x y b c,localRule x b c=localRule y b c → x=y by decide) _ _ _ _ w
  exact fun i => f (M-i).toNat i (by omega)


theorem notLater (g : ∀i,run (row u) 0 i=run (row v) (s+1) (i+a)) : False := by
  have y := (align g).2
  have f := g (edge u+1)
  rw [run,next,show edge u+1+a=edge v-↑s by omega,run,Rule30.step,
    (left v s).2 _ (by omega),(left v s).1,localRule,Bool.true_or] at f
  cases f

theorem disjoint (g : ∀i,run (row u) t i=run (row v) s (i+a)) :
    u=v ∧ t=s ∧ a=0 := by
  induction t generalizing s with
  | zero =>
    cases s with
    | succ s => exact False.elim (notLater g)
    | zero =>
      obtain ⟨x,y⟩ := align g
      unfold top at x
      have hu := shape u
      have hv := shape v
      have ha : a=0 := by omega
      exact ⟨uniquePack u v (by unfold edge age at y;omega),rfl,ha⟩
  | succ t ih =>
    cases s with
    | zero =>
      exact False.elim (notLater (u:=v) (v:=u) (a:= -a) (s:=t)
        (fun i => by rw [g,show i+-a+a=i by omega]))
    | succ s =>
      obtain ⟨x,y,z⟩ := ih (rewind g)
      exact ⟨x,by omega,z⟩

end Rule30.TrackChime.Frost.Flight.Ribbon
