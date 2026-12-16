import Rule30.CopperGuardPierHead

/-!
Signed placement from two independent counter lengths, the
initial age and the radix of the input word. No future launch
state, tick or exhaustion bound is evaluated in the layout.
-/
namespace Rule30.Copper.GuardPier
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

variable (p : Program) (w : Word)

def pitch := scale p*(2^w.length*8)*(1+(lead w).toNat)
def square := (age 0 w)^2
def layout (x y : Nat) : Int :=
  ↑(pitch p w*(2*square w*x))-↑(pitch p w*(2*square w*y+1))

theorem lattice : pitch p w=scale p*2^(index w+1) := by
  rw [pitch,index,Nat.add_assoc,Nat.pow_add]
  cases lead w <;> simp only [Bool.toNat,Nat.mul_assoc] <;> rfl

theorem minimum : 2^(2*w.length+2)≤square w := by
  have z := (Queue.Binary.bounds w).1
  have g : 2^(w.length+1)≤age 0 w := by
    rw [Nat.pow_succ,age,Nat.pow_zero,Nat.one_mul]
    omega
  rw [show 2*w.length+2=(w.length+1)*2 by omega,Nat.pow_mul]
  exact Nat.pow_le_pow_left g _

theorem below {x y : Nat} (l : x≤y) : layout p w x y≤0 := by
  have z := Nat.mul_le_mul_left (pitch p w) (Nat.le_trans
    (Nat.mul_le_mul_left (2*square w) l) (Nat.le_succ _))
  change pitch p w*(2*square w*x)≤pitch p w*(2*square w*y+1) at z
  unfold layout
  omega

theorem above {x y : Nat} (l : y<x) :
    ∃k, square w≤2*k+1 ∧ layout p w x y=↑(post p (index w) k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show y+1≤x from l)
  let k := square w-1+square w*n
  have a := minimum w
  have c := Nat.two_pow_pos (2*w.length+2)
  have e : 2*square w*(y+1+n)=2*square w*y+1+(2*k+1) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_assoc 2 (square w) n]
    unfold k
    omega
  refine ⟨k,by unfold k;omega,?_⟩
  rw [layout,e,Nat.mul_add,post,←lattice]
  omega

theorem budget (v : Word) (l : v.length≤2*w.length) :
    2*body v+5≤2*square w := by
  have a := minimum w
  have b := (Queue.Binary.bounds v).2
  have g := Nat.pow_le_pow_right (by decide : 0<2)
    (show v.length+1≤2*w.length+1 by omega)
  rw [Nat.pow_succ _ (2*w.length+1)] at a
  omega

theorem before {j k : Nat} (g : Ready p w j) (b : square w≤2*k+1) :
    distance p (age 0 w)+tick p w j≤post p j k := by
  have a : live p w j := fun i l => g.1 i (by omega)
  have e : (current p w).E=age 0 w := rfl
  have q := (Queue.Binary.reaches e a).2.1
  rw [e] at q
  rw [tick,distance,distance,←Nat.mul_add,q,post,age,Nat.pow_succ,
    Nat.mul_assoc (scale p),Nat.mul_assoc (2^j)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_trans (budget w _ g.2.2) (Nat.mul_le_mul_left _ b)))

end Rule30.Copper.GuardPier
