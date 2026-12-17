import Rule30.TrackFlagSlateMatch

/-! A raw packet bit chooses whether to pause at F+2. All eight
pauses are spent inside the epoch regardless of the bit. The
address accepts only the fixed strobe period and the tick. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Glide (P pos)
set_option Elab.async false
set_option maxHeartbeats 2900000

def travel (q e n : Nat) :=
  if Slate.enabled q e ∧ Slate.signal e=false ∧ 2≤n then n-1 else n

def amount (p : CTS.Program) (e t : Nat) :=
  depth e+min 8 ((if valid p e ∧ date p e-3≤t then 1 else 0)+travel (P p) e (t-finish p e))

def level (p : CTS.Program) (t : Nat) := amount p (epoch p t) t
def path (p : CTS.Program) (t : Nat) : Int := ↑t-2-↑(level p t)
def velocity (p : CTS.Program) (t : Nat) := path p t-path p (t-1)

def address (q t : Nat) : Int :=
  let e := (t/q).log2/16-1
  let a := q*phase q e
  let m := 4*(e+1)
  let k := if Slate.enabled q e ∧ a-3≤t then 1 else 0
  let d := 2*m+min 8 (k+travel q e (t-(a+m)))
  ↑t-2-↑d

theorem addressCorrect (p : CTS.Program) : address (P p)=path p := rfl

variable {p : CTS.Program} {e t : Nat}

theorem long (p : CTS.Program) (e : Nat) :
    finish p e+depth e+Glide.Raw.gap p+40<edge p (e+1) := by
  have y := period p e
  have f := spacious p e
  have m := Glide.Raw.margin p
  have c : P p≤edge p e := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [growth,finish,depth,duration]
  omega

theorem early (h : t<date p e-3) : amount p e t=depth e := by
  have f : date p e≤finish p e := Nat.le_add_right ..
  rw [amount,if_neg (fun v => Nat.not_le_of_lt h v.2),show t-finish p e=0 by omega]
  simp [travel]

theorem late (h : finish p e+8≤t) : amount p e t=depth (e+1) := by
  have f : date p e≤finish p e := Nat.le_add_right ..
  rw [amount,depth,depth,duration,duration]
  unfold travel valid
  by_cases g : Slate.enabled (P p) e
  · simp only [g,true_and,if_pos (by omega : date p e-3≤t)]
    split <;> omega
  simp only [g,false_and,if_false]
  omega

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
  rw [late (by omega),early (by omega)]

theorem speed (p : CTS.Program) (t : Nat) :
    path p (t+1)=path p t ∨ path p (t+1)=path p t+1 := by
  let e := epoch p (t+1)
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [path,path,straddle p t,level]
  unfold amount travel valid
  unfold e at *
  by_cases h : Slate.enabled (P p) (epoch p (t+1))
  · cases z : Slate.signal (epoch p (t+1)) <;>
      simp only [h,true_and,Bool.true_eq_false,false_and,if_false]
    all_goals repeat' split
    all_goals omega
  simp only [h,false_and,if_false]
  omega

theorem range (p : CTS.Program) (t : Nat) :
    -18-↑(t.log2/2:Nat)≤path p t-↑t ∧ path p t-↑t≤ -10 := by
  have a := TrackPairRead.Short.ascending (Nat.div_le_self t (P p))
  unfold path level amount depth duration epoch
  omega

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
  omega

end Rule30.TrackFlag.Walk.Feed
