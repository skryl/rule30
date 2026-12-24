import Rule30.CouplerStripeIgnitionInverse

/-! Decode a high branch from the current finite word alone.
The externally checked reader terminates after t plus 3, 8 or 10
inverse steps. It does not steer the forward orbit. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def identify (v : Mode) (n : Nat) : Bool × Bool :=
  if v.val=0 then (decide (n≠13),decide (n≠12))
  else (decide (n≠16),decide (n≠13))

private theorem tag : ∀v : Mode,∀d q : Bool,(d || q)=true →
    identify v (source v d q).length=(d,q) := by decide +kernel

def decode (v : Mode) (w : Word) (k : Nat) : Option (Bool × Bool × Nat) :=
  (scan w k).map fun y =>
    let u := identify v y.2.length
    (u.1,u.2,y.1-look v u.1 u.2)

theorem recover {v : Mode} {d q : Bool} (h : (d || q)=true) (t k : Nat) :
    decode v (data v d q t) k=
      if look v d q+t≤k then some (d,q,t) else none := by
  have s := scanExact (v:=v) h (look v d q+t) k
  dsimp only at s
  rw [add,(ancestor v d q h).2.2] at s
  rw [decode,data,s]
  split
  · simp only [Option.map,tag v d q h,Nat.add_sub_cancel_left]
  · rfl

theorem decoded {v : Mode} {d q : Bool} {t i : Nat} {w : Word}
    (h : (d || q)=true) (p : Frame (run (field v d q) (4+t)) i w)
    (k : Nat) (l : look v d q+t≤k) :
    decode v w k=some (d,q,t) := by
  rw [(p.unique (picture v d q t)).2,recover h,if_pos l]

theorem retained {v : Mode} {d q a b : Bool} {s t : Nat}
    (h : (d || q)=true) (g : (a || b)=true) (r : data v d q s=data v a b t) :
    d=a ∧ q=b ∧ s=t := by
  have e := congrArg (fun w => decode v w (look v d q+s+look v a b+t)) r
  dsimp only at e
  rw [recover h,recover g,if_pos (by omega),if_pos (by omega)] at e
  simpa using e

end Rule30.WriteChain.Ignition
