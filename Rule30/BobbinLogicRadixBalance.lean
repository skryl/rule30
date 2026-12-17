import Rule30.BobbinLogicRadixSplit
import Rule30.BobbinLogicEnergyCone

/-! The fresh quotient block contains one section at each cursor.
Its exact high count, phase-three count and next mass depend only
on the original one-step mass. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (rep)
open Branch (sec Quiet jump)
open Energy (threes mass sum)
set_option Elab.async false

theorem circle (i d : Digit) (a : d≠0) :
    ([i,i+d,i+d+d,i+d+d+d,i+d+d+d+d] : Tape).Perm [0,1,2,3,4] := by
  decide +revert +kernel

theorem join (w v : Tape) (i : Digit) :
    sec (w++v) i=sec w i++sec v (i+jump w) := by
  rw [sec,send.append,Affine.endAt];rfl

theorem five (w : Tape) (i : Digit) (a : ¬Quiet w) (f : Tape → Nat)
    (z : f []=0) (add : ∀x y,f (x++y)=f x+f y) :
    f (sec (rep w 5) i)=sum (fun j => f (sec w j)) := by
  have p := circle i (jump w) (fun d => a (transparent.mpr d))
  have b := p.foldr_eq' (f:=fun j n => f (sec w j)+n)
    (fun x _ y _ (u : Nat) => by dsimp;omega) 0
  have e (d : Digit) : sec [] d=[] := rfl
  simp only [rep,join,add,e,z,sum,List.foldr,Nat.add_assoc,Nat.add_zero] at b ⊢
  exact b

theorem times (w : Tape) (n : Nat) (f : Tape → Nat) (z : f []=0)
    (add : ∀x y,f (x++y)=f x+f y) : f (rep w n)=n*f w := by
  induction n with
  | zero => rw [rep,z,Nat.zero_mul]
  | succ n ih => rw [Action.rep.back,add,ih,Nat.succ_mul]

theorem cluster.length (x : Register) : (cluster x).length=5*mass x.block := by
  rw [cluster,Energy.mass.length,times _ _ mass rfl Energy.mass.join]

theorem cluster.threesEq {x : Register} (a : ¬Quiet x.block) :
    threes (cluster x)=mass x.block := by
  rw [cluster,five _ _ a threes rfl Energy.threes.join,Energy.total]

theorem cluster.massEq {x : Register} (a : ¬Quiet x.block) :
    mass (cluster x)=5*mass x.block := by
  rw [cluster,five _ _ a mass rfl Energy.mass.join,Energy.fair]

theorem cluster.quiet {x : Register} (a : ¬Quiet x.block) :
    Quiet (cluster x) ↔ 5 ∣ mass x.block := by
  rw [transparent,←Energy.threes.cursor,cluster.threesEq a]
  exact ⟨fun h => Nat.dvd_of_mod_eq_zero (congrArg Fin.val h),
    fun h => Fin.ext (Nat.mod_eq_zero_of_dvd h)⟩

theorem threes.input (x : Register) (n : Nat) :
    Energy.threes (Radix.input x n).ones=
      Energy.threes x.left+n*Energy.threes x.block+Energy.threes x.right := by
  simp only [Radix.input,Energy.threes.join,times _ _ Energy.threes rfl Energy.threes.join]

theorem cost {x : Register} {t : Nat} (a : Fires x t) (n : Nat) :
    n≤threes (turns (input x n) t).ones := by
  have g : 0<threes (orbit x t).block := by
    apply Nat.pos_of_ne_zero
    intro h
    exact a.2 (transparent.mpr (by rw [←Energy.threes.cursor,h];rfl))
  have e := Nat.mul_le_mul_left n g
  rw [Nat.mul_one] at e
  rw [a.1.actual,threes.input]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
