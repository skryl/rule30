import Rule30.CompassGrowthCounterDelayPad

/-!
An unused ray doubles as a physical timer input. Preserve the
entire reference suffix above the next required address. Below
it, a sufficiently wide blank interval separates the timer bit
from the far occupied edge.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Timer
open Delay (power ray Regular Shadow Even)
open Scale.Fresh (single Ready)

def slack (n t : Nat) := max (n+1) (t.log2+1)

variable {k : Nat} (p : Program k) (c : State k) (n t : Nat)

def base := Delay.seed p c (slack n t)
def index := power (base p c n t)-1+2*(n+1)
def site := single.train.ray (index p c n t)

theorem regular : Regular p c (base p c n t) := Delay.started p c _

theorem address (a : Even k) :
    site p c n t=ray k (state p (base p c n t) (n+1)) := by
  have g := regular p c n t
  have e := g.result.2.1
  rw [site,index,(g.always (n+1)).address,g.constant a]
  rw [show power (base p c n t)+2*(n+1)-1=power (base p c n t)-1+2*(n+1) by omega]

theorem before (a : Even k) :
    site p c n t<ray k (state p (base p c n t) n) := by
  rw [address p c n t a,state,Stop.successor]
  exact ((regular p c n t).always n).cut.2

theorem room :
    -↑(base p c n t).width+2*(t:Int)<site p c n t ∧ site p c n t<0 := by
  let u := base p c n t
  let i := index p c n t
  let h := slack n t
  have a : h+1≤power u := by
    let w := 2^(4*h)
    have f : u.width=(reference p w c).bound := (measured_at p w c).1
    have z : 4*h≤w.log2 :=
      (Nat.le_log2 (show w≠0 by exact Nat.ne_of_gt (Nat.two_pow_pos _))).mpr (Nat.le_refl _)
    rw [power,f,(Fast.index p w c).1]
    have := (Fast.index p w c).2.2
    omega
  have r : t<2^h := by
    by_cases e : t=0
    · rw [e];exact Nat.two_pow_pos _
    apply (Nat.log2_lt e).mp
    unfold h slack
    omega
  have j : h≤i ∧ i+2≤4*power u+1 := by
    change h≤power u-1+2*(n+1) ∧ power u-1+2*(n+1)+2≤4*power u+1
    unfold h slack at *
    omega
  have l := Nat.pow_le_pow_right (show 0<2 by decide) j.1
  have b := (single.train.bounds i).2
  have q : single.train.spacing i=2^i := by change 2^(-(0:Int)).toNat*2^i=_;simp
  rw [q] at b
  have e : 2^(4*power u+1)≤u.width := (regular p c n t).result.2.2.1
  have g := Nat.pow_le_pow_right (show 0<2 by decide) j.2
  rw [Nat.pow_succ _ (i+1),Nat.pow_succ _ i] at g
  have := (single.train.bounds i).1
  change -(u.width:Int)+2*↑t<0-↑(single.train.distance i) ∧ (0:Int)-↑(single.train.distance i)<0
  omega

def trimmed (u : Window) (j : Int) (b : Bool) : Window :=
  ⟨fun i => if i<j then decide (i= -(u.width:Int)) else if i=j then b else u.data i,u.width⟩

def row (b : Bool) := trimmed (base p c n t) (site p c n t) b
def referenceBit := (base p c n t).data (site p c n t)

theorem shape (b : Bool) :
    let u := base p c n t
    let v := row p c n t b
    let j := site p c n t
    Ready v.data (-↑v.bound) ∧ v.width=u.width ∧
      v.data j=b ∧ (∀ i>j, v.data i=u.data i) ∧
      ∀ i, -(u.width:Int)<i → i<j → v.data i=false := by
  let u := base p c n t
  let v := row p c n t b
  let j := site p c n t
  obtain ⟨g,r⟩ := room p c n t
  have l : -(u.width:Int)<j := by unfold j u;omega
  obtain ⟨_,z⟩ := (regular p c n t).holds
  have e : Ready v.data (-↑u.width) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp only [v,row,trimmed]
      rw [if_pos l,decide_eq_true rfl]
    · intro i hi
      change (if i<j then decide (i= -(u.width:Int)) else _)=_
      rw [if_pos (by omega),decide_eq_false (by omega)]
    intro i hi
    simp only [v,row,trimmed]
    rw [if_neg (by omega),if_neg (by omega),z.ready.high i hi]
  refine ⟨e,measured e (Nat.le_refl _),?_,?_,?_⟩
  · simp [row,trimmed]
  · intro i hi
    simp [row,trimmed,show ¬i<site p c n t by omega,show i≠site p c n t by omega]
  intro i hi hj
  simp [row,trimmed,hj,show i≠ -(↑(base p c n t).width:Int) by omega]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Timer
