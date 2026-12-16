import Rule30.TrackFlagWalkCalendar

/-! A one-way route in the frame x=t. When it pauses at an absolute
site, one moving ray passes behind it. Once passed, a ray is never
visited again. Each epoch uses two pauses before the trial and six
more three ticks apart starting at the final observation. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open TrackPairRead
open Glide (P pos)
set_option Elab.async false
set_option maxHeartbeats 2300000

def first (p : CTS.Program) (e : Nat) := date p e-(if valid p e then 5 else 4)

def pause (p : CTS.Program) (e t : Nat) : Prop :=
  t=first p e ∨ t=date p e-3 ∨ finish p e≤t ∧ t<finish p e+16 ∧ (t-finish p e)%3=0

instance (p : CTS.Program) (e t : Nat) : Decidable (pause p e t) := by
  unfold pause
  infer_instance

def amount (p : CTS.Program) (e t : Nat) :=
  depth e-2+(if first p e≤t then 1 else 0)+(if date p e-3≤t then 1 else 0)+
    min 6 ((t+3-finish p e)/3)

def level (p : CTS.Program) (t : Nat) := amount p (epoch p t) t

def path (p : CTS.Program) (t : Nat) : Int := ↑t-2-↑(level p t)
def velocity (p : CTS.Program) (t : Nat) := path p t-path p (t-1)

variable {p : CTS.Program} {e t : Nat}

theorem reaches (p : CTS.Program) (e t : Nat) :
    edge p (e+1)≤t ↔ e<epoch p t := by
  rw [edge,Nat.mul_comm,←Nat.le_div_iff_mul_le (pos p),cycle,epoch]
  by_cases u : t/P p=0
  · rw [u,Nat.log2_zero]
    have := Nat.two_pow_pos (exponent (e+1))
    omega
  rw [←Nat.le_log2 u,exponent]
  omega

theorem within (p : CTS.Program) (e t : Nat) :
    epoch p t=e ↔ (e=0 ∨ edge p e≤t) ∧ t<edge p (e+1) := by
  have a := reaches p e t
  cases e with
  | zero => omega
  | succ e => have b := reaches p e t;omega

theorem spacing (p : CTS.Program) (e : Nat) :
    first p e<date p e-3 ∧ date p e-3<finish p e ∧ date p e≤first p e+5 := by
  have a := window p e
  unfold first finish duration
  split <;> omega

theorem earlyAmount (h : t<first p e) : amount p e t=depth e-2 := by
  have f := spacing p e
  rw [amount,if_neg (by omega),if_neg (by omega),show (t+3-finish p e)/3=0 by omega]
  simp

theorem lateAmount (h : finish p e+16≤t+1) : amount p e t=depth e+6 := by
  have f := spacing p e
  rw [amount,if_pos (by omega),if_pos (by omega),Nat.min_eq_left (by omega),depth,duration]
  omega

theorem stepBit (t v : Nat) (h : 0<t) :
    (if v≤t then 1 else 0)=(if v≤t-1 then 1 else 0)+(if v=t then 1 else 0) := by
  repeat' split
  all_goals omega

theorem stepTail (t v : Nat) (h : 0<t) :
    min 6 ((t+3-v)/3)=min 6 ((t-1+3-v)/3)+
    (if v≤t ∧ t<v+16 ∧ (t-v)%3=0 then 1 else 0) := by
  split <;> omega

theorem straddle (p : CTS.Program) (t : Nat) :
    level p t=amount p (epoch p (t+1)) t := by
  let e := epoch p t
  let d := epoch p (t+1)
  have a := (within p e t).mp rfl
  have b := (within p d (t+1)).mp rfl
  have u : e≤d := by
    by_cases y : d<e
    · have x := (reaches p d t).mpr y
      omega
    omega
  by_cases h : d=e
  · exact congrArg (fun k => amount p k t) h.symm
  have g := (reaches p e (t+1)).mpr (show e<d by omega)
  have q : t+1=edge p (e+1) := by omega
  have m : d=e+1 := (within p _ _).mpr ⟨.inr (by omega),by
    have f := growth p (e+1)
    omega⟩
  change amount p e t=amount p d t
  rw [m]
  have y := window p e
  have z := window p (e+1)
  have w := spacing p (e+1)
  rw [lateAmount (by omega),earlyAmount (by omega),depth,depth,duration,duration]
  omega

theorem relative (h : epoch p t=e) (g : 0<t) :
    velocity p t=if pause p e t then 0 else 1 := by
  have a := straddle p (t-1)
  rw [Nat.sub_add_cancel g,h] at a
  have y := spacing p e
  rw [velocity,path,path,a,level,h,amount,amount,stepBit t (first p e) g,stepBit t (date p e-3) g,stepTail t _ g]
  unfold pause
  repeat' split
  all_goals omega

theorem speed (p : CTS.Program) (t : Nat) :
    path p (t+1)=path p t ∨ path p (t+1)=path p t+1 := by
  have a := relative (p:=p) (t:=t+1) rfl (by omega)
  rw [velocity,Nat.add_sub_cancel] at a
  split at a <;> omega

theorem range (p : CTS.Program) (t : Nat) :
    -16-↑(t.log2/2:Nat)≤path p t-↑t ∧ path p t-↑t≤ -8 := by
  have a := Short.ascending (Nat.div_le_self t (P p))
  unfold path level amount depth duration epoch
  repeat' split
  all_goals omega

theorem neverReturns (p : CTS.Program) (t u : Nat) (h : t≤u) :
    path p u-↑u≤path p t-↑t := by
  induction h with
  | refl => omega
  | @step u h ih =>
    have := speed p u
    change path p (u+1)-↑(u+1:Nat)≤path p t-↑t
    omega

theorem leaves (p : CTS.Program) (e t : Nat) (h : edge p (e+1)≤t) :
    path p t-↑t<ray e := by
  have := (reaches p e t).mp h
  unfold path level amount ray depth duration
  repeat' split
  all_goals omega

end Rule30.TrackFlag.Walk
