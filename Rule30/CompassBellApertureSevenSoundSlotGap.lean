import Rule30.CompassBellApertureSevenSoundTransfer

/-! Changing the writes in one block of slots gives an exact
rank displacement. Different block starts have different
2-adic valuations, irrespective of the exterior data. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open SparseTag
open Rotor.Front.Pair.Compass.Queue (formula)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate, launch → ignite

def series : Nat → Nat
  | 0 => 0
  | m+1 => 1+2^42*series m
def odd (n : Nat) := series (n+1)*(2^(42*(4*(n+1)+1))-1)
def power (n p : Nat) := 42*(n+1+p)+22
def gap (n p : Nat) := 2^(power n p)*odd n

theorem residue (n : Nat) : odd n%64=63 := by
  have g : series (n+1)%64=1 := by
    rw [series,Nat.add_mod,Nat.mul_mod,show 2^42%64=0 from rfl,Nat.zero_mul]
  have v : 2^(42*(4*(n+1)+1))%64=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 6≤42*(4*(n+1)+1)))
  have y := Nat.two_pow_pos (42*(4*(n+1)+1))
  rw [odd,Nat.mul_mod,g]
  omega

theorem amount (m : Nat) :
    digit (runOf m true)=digit (runOf m false)+2^22*series m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show runOf (m+1) true=unit true++runOf m true from rfl,
      show runOf (m+1) false=unit false++runOf m false from rfl,
      concatenate,concatenate,ih,
      show digit (unit true)=digit (unit false)+2^22 from rfl,
      show (unit true).length=14 from rfl,show (unit false).length=14 from rfl,
      series,Nat.mul_add (2^22),Nat.mul_add (2^(3*14)),←Nat.mul_assoc,←Nat.mul_assoc]
    omega

private theorem trade (p a f d x g t z : Nat) (l : 1≤f*g) :
    p+a*(x+f*(t+g*(x+d+f*z)))+1=
    p+a*(x+d+f*(t+g*(x+f*z)))+1+a*(d*(f*g-1)) := by
  rw [Nat.add_right_comm _ 1,Nat.add_assoc p _ (a*(d*(f*g-1))),←Nat.mul_add]
  apply congrArg (fun b => p+a*b+1)
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm d (f*g),
    show x+d+f*z=x+f*z+d by omega,Nat.mul_add g,←Nat.add_assoc t,Nat.mul_add f,
    ←Nat.mul_assoc f g]
  have y := Nat.mul_le_mul_right d l
  omega

namespace Data
variable (a : Data) (p : Nat)

def head := a.stem++runOf p true
def bridge := runOf (a.m-p) true++a.center++runOf p false
def tail := runOf (a.m-p) false++a.finish

theorem split (b : Bool) :
    a.raw p b=a.head p++(runOf a.m b++(a.bridge p++(runOf a.m (!b)++a.tail p))) := by
  rw [a.bands,(a.parts p b).1,(a.parts p b).2]
  simp only [head,bridge,tail,List.append_assoc]

theorem headLength : (a.head p).length=14*(a.m+p) := by
  rw [head,stem,List.length_append,width,a.lw,span,m];omega

theorem bridgeLength (l : p≤a.m) : (a.bridge p).length=14*(3*a.m+1) := by
  rw [bridge,List.length_append,List.length_append,a.middle,span,span]
  omega

theorem difference (l : p≤a.m) :
    ignite 0 (a.raw p false)=ignite 0 (a.raw p true)+gap a.n p := by
  rw [a.split,a.split,show (!false)=true from rfl,show (!true)=false from rfl,
    formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  simp only [concatenate,a.headLength,a.bridgeLength p l,span,amount]
  have g : gap a.n p=2^(3*(14*(a.m+p)))*(2^22*series a.m*
      (2^(3*(14*a.m))*2^(3*(14*(3*a.m+1)))-1)) := by
    rw [gap,power,odd,←Nat.pow_add 2 (3*(14*a.m)),m,
      show 3*(14*(a.n+1))+3*(14*(3*(a.n+1)+1))=42*(4*(a.n+1)+1) by omega,
      show 3*(14*(a.n+1+p))=42*(a.n+1+p) by omega,
      Nat.pow_add 2 _ 22]
    simp only [Nat.mul_assoc]
  rw [g]
  exact trade _ _ _ _ _ _ _ _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
