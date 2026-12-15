import Rule30.ForwardLoomFunnelInstall

/-! Every launch through the first marked write occupies the
same oscillator phase. The physical hold time changes with every
choice of the raw prefix, at fixed length and fixed contact site. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)

variable (xs : Word) (v : Bool)

def stamp := Flare.Focus.Path.elapsed program (words xs v)
def atTick (i : Nat) := cadence*stamp xs v i

theorem due : stamp xs true (size xs.length+1)+shift xs=period xs.length := by
  have h := (Flare.Focus.Path.reaches (active xs)).2
  rw [←stage,generated,age] at h
  change baseAge xs.length true+shift xs+stamp xs true (size xs.length+1)=limitAge xs.length at h
  unfold period
  omega

theorem time : atTick xs true (size xs.length+1)=contact xs := by
  change cadence*stamp xs true _=cadence*period xs.length-cadence*shift xs
  rw [←due,Nat.mul_add,Nat.add_sub_cancel]

theorem progress {i k : Nat} (g : Flare.Focus.Path.live program (words xs v) k) (a : i<k) :
    atTick xs v i<atTick xs v k := by
  have h := Flare.Focus.Path.earlier (loaded xs v) rfl g a
  unfold atTick cadence stamp
  omega

theorem prior (i : Nat) (a : i≤size xs.length) : atTick xs v i<contact xs := by
  cases v with
  | true => rw [←time];exact progress xs true (active xs) (by omega)
  | false =>
    have h := (Flare.Focus.Path.reaches (available xs false)).2
    rw [←stage,entered,age] at h
    change baseAge xs.length false+shift xs+stamp xs false (size xs.length)=
      launch (3*size xs.length) [] at h
    rw [vacant] at h
    have e : stamp xs false i≤stamp xs false (size xs.length) := by
      rcases Nat.lt_or_eq_of_le a with l|rfl
      · exact Nat.le_of_lt (Flare.Focus.Path.earlier (loaded xs false) rfl (available xs false) l)
      exact Nat.le_refl _
    have z : 2^index xs.length≤2^(3*size xs.length) :=
      Nat.pow_le_pow_right (by decide) (by unfold size index;omega)
    have f : limitAge xs.length=2^(3*size xs.length)*440 := by
      rw [limitAge,formula,Nat.mul_succ 3,Nat.pow_add,Nat.mul_assoc]
      rfl
    have d := due xs
    rw [period,contribution,f] at d
    rw [←time]
    unfold atTick cadence
    have pos := Nat.two_pow_pos (3*size xs.length)
    omega

theorem delayed : cadence≤contact xs := by
  have u := prior xs true 0 (Nat.zero_le _)
  rw [←time] at u ⊢
  unfold atTick cadence at *
  omega

theorem separate {xs ys : Word} (e : xs.length=ys.length) (h : contact xs=contact ys) : xs=ys := by
  have g := congrArg period e
  have a := due xs
  have b := due ys
  rw [←time,←time] at h
  unfold atTick cadence at h
  exact distinct e (by omega)

theorem separateFailure {xs ys : Word} (e : xs.length=ys.length) (h : failure xs=failure ys) :
    xs=ys := by
  change contact xs+delay (spec xs.length true).ticks+1=
    contact ys+delay (spec ys.length true).ticks+1 at h
  rw [e] at h
  exact separate e (by omega)

end Rule30.ForwardLoom.Funnel
