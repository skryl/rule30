import Rule30.QueueVetoDecoyAge
import Rule30.CouplerRankRead

/-! The first two moving cells below the fixed high header both
return after two ticks. Consequently every address at or after
the second generated tape uses the outgoing signal in its test. -/
namespace Rule30.QueueVeto.Frontier.Uniform.Decoy
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b : Bool)

private theorem second : (clock w b).tap 1<crown w.length-2 := by
  have a : (clock w b).d=crown w.length := rfl
  have g := (clock w b).change 1
  have e := (clock w b).decrease 0
  rw [Nat.zero_add] at e
  have d : (clock w b).tap 0<crown w.length := by
    apply Int.lt_of_not_ge
    intro h
    exact ((clock w b).change 0).1 ((clock w b).fixed _ _ (by omega))
  have p (t : Nat) : frame (line w b) t (crown w.length)=true := by
    rw [Ruler.same (Uniform.upper w b) _ _ (Int.le_refl _),moving _ _ _ _ (Int.le_refl _),
      train,if_neg (by unfold crown;omega),if_neg (by unfold crown;omega),decide_eq_true rfl]
  apply Int.lt_of_not_ge
  intro h
  have q : (clock w b).tap 1=crown w.length-2 := by omega
  apply g.1
  rw [q,row,show 2^(1:Nat)=1+1 by decide,HiddenTile.advance,
    show crown w.length-2+2=crown w.length by omega,p,localRule,Bool.or_true,
    HiddenTile.advance _ 0 (crown w.length-2),
    show crown w.length-2+2=crown w.length by omega,p,localRule,Bool.or_true,Ruler.origin]
  simp only [clock,Bool.xor_true,Bool.not_not]

theorem behind : (clock w b).tap (command w.length)<0 := by
  have v (k : Nat) : (clock w b).tap (k+1)+↑(k+1:Nat)<crown w.length-1 := by
    induction k with
    | zero => rw [Nat.zero_add];have := second w b;omega
    | succ k ih => have := (clock w b).decrease (k+1);omega
  have a := geometry w.length
  have e := v (command w.length-1)
  rw [Nat.sub_add_cancel (by omega)] at e
  unfold rank at a
  omega

theorem exclude {j t : Nat} {x : Row} {u : Word}
    (h : (clock w b).E+t=age j u) (a : command w.length≤j)
    (d : Rightmost x ((clock w b).row t) 0)
    (m k : Nat) (v : Word) (l : command w.length≤k) :
    ¬parse (clock w b) m x k v=true := by
  intro p
  have f := Coupler.Rank.shared h d p
    (show (0:Int)≤(clock w b).d by change 0≤crown w.length;have := geometry w.length;omega)
    (show command w.length≤Queue.Binary.bits (clock w b) m k v by unfold Queue.Binary.bits;omega)
  have e : 2^command w.length∣age j u :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 a) (Queue.Binary.aligned ..)
  have g : 2^command w.length∣age k v :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Queue.Binary.aligned ..)
  exact Int.not_le.mpr (behind w b)
    (f.mp ((Nat.mod_eq_zero_of_dvd e).trans (Nat.mod_eq_zero_of_dvd g).symm))

end Rule30.QueueVeto.Frontier.Uniform.Decoy
