import Rule30.TrackSeedInput

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

variable {u v : Word} {t s : Nat} {a : Int}

theorem align (g : ∀i,run (input u) t i=run (input v) s (i+a)) :
    a=0 ∧ pad u+t=pad v+s := by
  have p : -(pad u:Int)-t+a≥ -(pad v:Int)-s := by
    apply Int.le_of_not_gt;intro e
    have := g (-(pad u:Int)-t)
    rw [(left u t).1,(left v s).2 _ e] at this;cases this
  have q : -(pad v:Int)-s-a≥ -(pad u:Int)-t := by
    apply Int.le_of_not_gt;intro e
    have := g (-(pad v:Int)-s-a)
    rw [(left u t).2 _ e,Int.sub_add_cancel,(left v s).1] at this;cases this
  have r : (pad u:Int)+t+a≤ (pad v:Int)+s := by
    apply Int.le_of_not_gt;intro e
    have := g ((pad u:Int)+t)
    rw [(right u t).1,(right v s).2 _ e] at this;cases this
  have z : (pad v:Int)+s-a≤(pad u:Int)+t := by
    apply Int.le_of_not_gt;intro e
    have := g ((pad v:Int)+s-a)
    rw [(right u t).2 _ e,Int.sub_add_cancel,(right v s).1] at this;cases this
  omega

theorem rewind (g : run (input u) (t+1)=run (input v) (s+1)) :
    run (input u) t=run (input v) s := by
  let M : Int := (pad u:Int)+t+pad v+s+1
  have f (n : Nat) (i : Int) (z : M≤i+n) :
      run (input u) t i=run (input v) s i := by
    induction n generalizing i with
    | zero =>
      unfold M at z
      rw [(right u t).2 _ (by omega),(right v s).2 _ (by omega)]
    | succ n ih =>
      have w := congrFun g (i+1)
      rw [run,run,step,step,show i+1-1=i by omega,
        ih (i+1) (by omega),ih (i+1+1) (by omega)] at w
      exact (show ∀x y b c,localRule x b c=localRule y b c → x=y by decide) _ _ _ _ w
  exact funext fun i => f (M-i).toNat i (by omega)

end Rule30.TrackSeed
