import Rule30.GridDelayTransfer

/-!
Read a nonnegative counter as a single physical bit after any prefix
of signed updates. A zero emits the active edge at the reference date.
Any positive balance leaves the pair idle at that date. Both cases
continue executing on the same orbit.
-/
namespace Rule30.Grid.DelayWord
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

def part (x : Word) (g : Nat) (es : List Edit) :=
  write true 1 x ++ tests true (guard x.length g) ++ modify es

def total (x : Word) (es : List Edit) : Int := ↑(number x)+amount es

def testCount (n g : Nat) (es : List Edit) := limit n+guard n g+2*bias es
def flipCount (n : Nat) (es : List Edit) := 2*n+2*turns es

def depth (n g : Nat) (es : List Edit) :=
  104895*testCount n g es+1242*flipCount n es

def cyclePhase (n g : Nat) (es : List Edit) :=
  2457*testCount n g es+32*flipCount n es

def reference (n g : Nat) (es : List Edit) :=
  80163*testCount n g es+954*flipCount n es+918*bias es+699

def probe (x : Word) (g : Nat) (es fs : List Edit) (u : Word) : Int :=
  Scale.start (script x g (es++fs) u)-↑(depth x.length g es)

theorem split_part (x : Word) (g : Nat) (es fs : List Edit) (u : Word) :
    script x g (es++fs) u=part x g es++(modify fs++ask 1 u) := by
  simp only [script,part,after,modify,List.flatMap_append,List.append_assoc]

theorem subtotal (x : Word) (g : Nat) (es : List Edit) :
    value (part x g es) false=false ∧
    (score (part x g es) false:Int)=↑(bias es)+total x es ∧
    trials (part x g es)=testCount x.length g es ∧
    Scale.flips (part x g es)=flipCount x.length es := by
  obtain ⟨v,p,t,f⟩ := sample true false (guard x.length g)
  obtain ⟨m,q,r,b⟩ := modified es
  obtain ⟨l,d⟩ := geometry true 1 x
  simp only [part,value_add,restore,v,m,Balance.add,p,tally,if_true,Nat.one_mul,
    trials_add,l,t,r,flips_add,d,f,b,testCount,flipCount,total,number,
    show points (some true) false=0 from rfl,Nat.mul_zero,Nat.add_zero]
  exact ⟨trivial,by omega,trivial,trivial⟩

theorem distance (x : Word) (g : Nat) (es : List Edit) :
    spanOf (part x g es)=depth x.length g es ∧
    phaseOf (part x g es)=cyclePhase x.length g es ∧
    (tickOf (part x g es):Int)=↑(reference x.length g es)+918*total x es := by
  obtain ⟨v,p,t,f⟩ := subtotal x g es
  simp only [spanOf,phaseOf,tickOf,depth,cyclePhase,reference,t,f,v,show wait false=699 from rfl]
  exact ⟨trivial,trivial,by omega⟩

theorem intermediate (x : Word) (g : Nat) (es fs : List Edit) (u : Word) :
    Signal (install x g (es++fs) u) (probe x g es fs u)
      (cyclePhase x.length g es) (tickOf (part x g es)) false := by
  have h := trace (k:=bound (es++fs) u) (split_part x g es fs u)
  obtain ⟨w,p,_⟩ := distance x g es
  rw [w,p,(subtotal x g es).1] at h
  exact h

/-- A coincidence test against any known lower bound j. -/
theorem compare (x : Word) (g : Nat) (es fs : List Edit) (u : Word)
    (j : Nat) (h : ↑j≤total x es) :
    let t := reference x.length g es+918*j
    run (install x g (es++fs) u) t (probe x g es fs u+↑t)=true ↔ ↑j<total x es := by
  have a := intermediate x g es fs u
  have f := (distance x g es).2.2
  let t := reference x.length g es+918*j
  change frame _ t _=true ↔ _
  by_cases e : ↑j=total x es
  · rw [show t=tickOf (part x g es) by unfold t;omega,a.2.2.1]
    simp [e]
  have r : t<tickOf (part x g es) := by unfold t;omega
  rw [a.1 t r]
  have p : pair (17+cyclePhase x.length g es+t)=
      pair (17+cyclePhase x.length g es+tickOf (part x g es)) := by
    unfold t pair
    rw [show (17+cyclePhase x.length g es+(reference x.length g es+918*j))%34=
      (17+cyclePhase x.length g es+tickOf (part x g es))%34 by omega]
  exact iff_of_true (p ▸ a.2.1) (by omega)

/-- A single cell distinguishes zero from every positive count. -/
theorem nonzero (x : Word) (g : Nat) (es fs : List Edit) (u : Word)
    (h : 0≤total x es) :
    let t := reference x.length g es
    run (install x g (es++fs) u) t (probe x g es fs u+↑t)=true ↔ 0<total x es :=
  compare x g es fs u 0 h

/-- The reference ray, like the reference date, ignores signs, raw
letters, generated digits and the outcome of every preceding test. -/
theorem location (x : Word) (g : Nat) (es fs : List Edit) (u : Word) :
    probe x g es fs u=
      208+24732*↑(testCount x.length g (es++fs)+limit u.length)+
      288*↑(flipCount x.length (es++fs))-↑(depth x.length g es) := by
  have p := (Scale.layout (script x g (es++fs) u) (bound (es++fs) u)).1
  rw [Scale.pin,(shape ..).1,(shape ..).2] at p
  unfold probe testCount flipCount
  omega

theorem undo (x : Word) (g : Nat) (es fs : List Edit) (u y : Word) :
    Scale.detector.eventually (install x g (es++(true,y)::(false,y)::fs) u) ↔
      Scale.detector.eventually (install x g (es++fs) u) := by
  rw [alarm,alarm]
  have v (as bs : List Edit) : amount (as++bs)=amount as+amount bs := by
    induction as with
    | nil => simp [amount]
    | cons a as ih => simp only [amount,List.cons_append,List.map_cons,List.sum_cons] at *;omega
  rw [v,cancel,v]

end Rule30.Grid.DelayWord
