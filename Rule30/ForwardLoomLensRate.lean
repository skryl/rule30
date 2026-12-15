import Rule30.ForwardLoomLensCode

/-! Choose the rate from the length alone. The trial at the
negative reference is an off-schedule date. Both rates preserve
the full literal sequence of earlier Queue heads. -/
namespace Rule30.SparseTag.Ratio.Lens
open ForwardLoom
open ForwardLoom.Lens (tune factor dark confirmed)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def phaseFlag : Glass.Rule := fun i _ =>
  decide (Rotor.Front.Pair.Compass.Queue.phase program (3*i)≠target.mark)

variable (n : Nat)

def panel := Glass.ref program phaseFlag (index n)
def exponent := address n-84*(n+1)-7
def select := tune (panel n) (index n) (payload n) (gap n) (exponent n)
def rate := factor (select n)
def baseAge := rate n*age n
def entry (b : Bool) := rate n*launch 0 (raw n b)

theorem rateBound : rate n=1 ∨ rate n=1+2^(address n-84*(n+1)-3) := by
  have g : address n-84*(n+1)-3=4+exponent n := by
    unfold exponent address index size
    omega
  unfold rate select tune factor
  split
  · right;rw [g,Nat.pow_add]
  left;omega

theorem positive : 0<rate n := by unfold rate factor;omega

theorem power : (panel n).P=(Focus.Path.seed program).P :=
  ((Glass.root program).header phaseFlag (index n+1)).P

theorem dyadic : (panel n).P=2^28 := by rw [power];rfl

theorem all {i : Nat} (l : i≤index n) : Glass.Ready phaseFlag (panel n) i :=
  (Glass.root program).all phaseFlag (index n+1) i (by omega)

private theorem odd (a : Nat) (p : 0<a) : (262143*(2^a-1))%2=1 := by
  have h : (2^a-1)%2=1 := by
    cases a with
    | zero => omega
    | succ a => rw [Nat.pow_succ];have := Nat.two_pow_pos a;omega
  rw [Nat.mul_mod,h]

theorem pulse (b : Bool) :
    (panel n).row (entry n b+baseAge n) ((panel n).tap (address n+1))=b := by
  rw [entry,baseAge,←Nat.mul_add]
  cases b
  · rw [difference,show launch 0 (raw n true)+gap n+age n=launch 0 (raw n true)+age n+gap n
      by omega,arrival]
    have d : exponent n+4=address n-84*(n+1)-3 := by
      unfold exponent address index size
      omega
    exact dark (panel n) (index n) (payload n) (gap n) (exponent n)
      (by rw [d];exact stride n) (odd (42*(n+1)) (by omega))
  let v := [false,false,false]++stream (Depth.arm ((3*half n+1)/2) false++
    Depth.group ((half n+1)/2))
  have a : payload n=true::v := rfl
  rw [arrival,a,address]
  have y := confirmed (panel n) (all n (Nat.le_refl (index n))) v (select n)
  rw [Glass.slot] at y
  exact y

theorem sense : Focus.sense (panel n) (address n)=true := by
  have h := (all n (Nat.le_refl _)) true
  exact (Strike.high (panel n) (address n) []).symm.trans (congrArg Prod.fst h)

end Rule30.SparseTag.Ratio.Lens
