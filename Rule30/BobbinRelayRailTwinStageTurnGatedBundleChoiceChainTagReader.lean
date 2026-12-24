import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagRun

/-!
A three-ray clock changes phase once per pulse. At a pair boundary
the arrival of the next head exposes a physical command, combining
the new head with the stored phase predicate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Reader

variable {x s : Tape} {n i j B r : Nat} {a b : Bool}

def word (b : Bool) := if b then 6 else 2
def odd (i : Nat) := i%2==1

def ready (x : Tape) (n : Nat) (b : Bool) :=
  Window x n 3 (word b).testBit

private theorem append (u t : Trace) (x : Tape) :
    fillTrace (u++t) x=fillTrace u (fillTrace t x) := by
  induction u with
  | nil => rfl
  | cons q u ih => rw [List.cons_append,fillTrace,ih,fillTrace]

private theorem one (x : Tape) (b : Bool)
    (e : ∀u<3,x u=(word b).testBit u) :
    ∀u<3,fillTrace pulse x u=(word (!b)).testBit u := by
  intro u h
  rw [fillLocalMany e _ _ h,Repeat.many_ok]
  have z : Repeat.manyBits pulse (word b)%2^3=word (!b) := by
    cases b <;> decide +kernel
  have t := congrArg (fun v : Nat => v.testBit u) z
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] using t

theorem clock (x : Tape) (b : Bool) (e : ∀u<3,x u=(word b).testBit u) (m : Nat) :
    ∀u<3,fillTrace (train pulse [] m) x u=(word (b ^^ odd m)).testBit u := by
  induction m with
  | zero => simpa [odd,train,fillTrace] using e
  | succ m ih =>
    have f : odd (m+1)=(!odd m) := by
      unfold odd
      apply Bool.eq_iff_iff.mpr
      simp;omega
    rw [train,append,show (b ^^ odd (m+1))=(!(b ^^ odd m)) by rw [f];cases b <;> cases odd m <;> rfl]
    exact one _ _ ih

theorem aligned (h : Ahead x n (B+i)) (v : ready x n (odd B)) (l : r≤i) :
    ready (steps x (15*(B+r))) n (odd r) := by
  have t := Renew.prefixTrain h (r:=B+r) (by omega)
  have z : (odd B ^^ odd (B+r))=odd r := by
    by_cases e : B%2=1
    · rw [show odd B=true by simp [odd,e]]
      apply Bool.eq_iff_iff.mpr
      simp [odd];omega
    rw [show odd B=false by simp [odd,e]]
    apply Bool.eq_iff_iff.mpr
    simp [odd];omega
  intro u a
  change drop (steps x (15*(B+r))) n u=_
  rw [Repeat.before,t,clock (drop x n) _ v _ u a,z]

private theorem head {u t : Trace} (h : Future x n (u++t)) :
    Future x n u := by
  unfold Future at *
  rw [List.length_append,steps_add,Nat.add_comm u.length,Profile.join,
    reverse_cancel,List.reverse_append] at h
  exact (List.append_inj h ((size _ _ _).trans List.length_reverse.symm)).2

private theorem aheadPulse (h : Ahead x n (B+i)) (l : r<i) :
    Future (steps x (15*(B+r))) n (digits "21201212") := by
  have t := Renew.prefixTrain h (r:=B+r+1) (by omega)
  rw [Nat.mul_succ,steps_add,Nat.add_comm (15*(B+r)),Profile.join,train] at t
  have e : trace (steps (steps x (15*(B+r))) 15) n 15=pulse :=
    (List.append_inj t (by rw [size];rfl)).1
  exact head (t:=digits "1212020") e

def outcome (w a : Bool) := if w then (if a then 6 else 1) else 3
def event (w a : Bool) := if w then (lead a).take 8 else digits "21201212"

theorem trigger (v : ready x n false) (h : Future x n (event b a)) :
    Window (steps x 8) n 3 (outcome b a).testBit := by
  have t : trace (steps x 8) n 8=(event b a).reverse := by
    cases b <;> cases a <;> exact h
  have e : Repeat.manyBits (event b a).reverse (word false)%2^3=outcome b a := by
    cases b <;> cases a <;> decide +kernel
  intro u l
  change drop (steps x 8) n u=_
  rw [Repeat.before,t,fillLocalMany (x:=drop x n) (y:=(word false).testBit) v _ u l,
    Repeat.many_ok]
  have g := congrArg (fun z : Nat => z.testBit u) e
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] using g

theorem extract (h : Primed x n pulse (15*(B+i)) (lead a))
    (v : ready x n (odd B)) (l : 2*r≤i) :
    Window (steps x (15*(B+2*r)+8)) n 3 (outcome (2*r==i) a).testBit := by
  have p := AndWave.exactFront h
  have e := aligned p v l
  rw [show odd (2*r)=false by simp [odd]] at e
  rw [steps_add]
  apply trigger e
  by_cases t : 2*r=i
  · rw [t,beq_self_eq_true]
    exact head (u:=(lead a).take 8) (t:=(lead a).drop 8) (by rw [List.take_append_drop];exact h.mark)
  rw [show (2*r==i)=false by simp [t]]
  exact aheadPulse p (by omega)

end Reader

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
