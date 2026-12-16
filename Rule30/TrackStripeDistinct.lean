import Rule30.TrackStripeImpact

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

variable {u v : Word} {t s : Nat} {a : Int}

theorem align (g : ∀i,run (input u) t i=run (input v) s (i+a)) :
    (t:Int)+a=s ∧ edge u-t+a=edge v-s := by
  have p : edge u-t+a≥ edge v-s := by
    apply Int.le_of_not_gt;intro e
    have := g (edge u-t)
    rw [(left u t).1,(left v s).2 _ e] at this;cases this
  have q : edge v-s-a≥ edge u-t := by
    apply Int.le_of_not_gt;intro e
    have := g (edge v-s-a)
    rw [(left u t).2 _ e,Int.sub_add_cancel,(left v s).1] at this;cases this
  have r : (t:Int)+a≤ (s:Int) := by
    apply Int.le_of_not_gt;intro e
    have := g ((t:Int))
    rw [(right u t).1,(right v s).2 _ e] at this;cases this
  have z : (s:Int)-a≤(t:Int) := by
    apply Int.le_of_not_gt;intro e
    have := g ((s:Int)-a)
    rw [(right u t).2 _ e,Int.sub_add_cancel,(right v s).1] at this;cases this
  omega

theorem rewind (g : ∀i,run (input u) (t+1) i=run (input v) (s+1) (i+a)) :
    ∀i,run (input u) t i=run (input v) s (i+a) := by
  let M : Int := t+s+1+max 0 (-a)
  have f (n : Nat) (i : Int) (z : M≤i+n) :
      run (input u) t i=run (input v) s (i+a) := by
    induction n generalizing i with
    | zero =>
      unfold M at z
      rw [(right u t).2 _ (by omega),(right v s).2 _ (by omega)]
    | succ n ih =>
      have w := g (i+1)
      rw [run,run,step,step,show i+1-1=i by omega,
        show i+1+a-1=i+a by omega,show i+1+a+1=i+1+1+a by omega,
        ih (i+1) (by omega),ih (i+1+1) (by omega)] at w
      exact (show ∀x y b c,localRule x b c=localRule y b c → x=y by decide) _ _ _ _ w
  exact fun i => f (M-i).toNat i (by omega)


theorem notLater (g : ∀i,run (input u) 0 i=run (input v) (s+1) (i+a)) : False := by
  have y := (align g).2
  have f := g (edge u+1)
  rw [run,low,show edge u+1+a=edge v-↑s by omega,run,step,
    (left v s).2 _ (by omega),(left v s).1,localRule,Bool.true_or] at f
  cases f

theorem disjoint (g : ∀i,run (input u) t i=run (input v) s (i+a)) :
    u=v ∧ t=s ∧ a=0 := by
  induction t generalizing s with
  | zero =>
    cases s with
    | succ s => exact False.elim (notLater g)
    | zero =>
      obtain ⟨x,y⟩ := align g
      unfold edge at y
      exact ⟨TrackSeed.inject (by omega),rfl,by omega⟩
  | succ t ih =>
    cases s with
    | zero =>
      exact False.elim (notLater (u:=v) (v:=u) (a:= -a) (s:=t)
        (fun i => by rw [g,show i+-a+a=i by omega]))
    | succ s =>
      obtain ⟨x,y,z⟩ := ih (rewind g)
      exact ⟨x,by omega,z⟩

end Rule30.TrackStripe
