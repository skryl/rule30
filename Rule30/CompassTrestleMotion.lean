import Rule30.ForwardLocal

/-!
Four persistent markers for a local strict record.

Positions are in thirds of one site. All controller branches use exact
coincidences or raw cells. An exchange only changes which marker plays
which role. The natural indices of the invariant are proof parameters.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open Queue (budget)
open ForwardLocal (rate)

structure Bank where
  inwards : Int
  outwards : Int
  hand : Int
  spare : Int
  shade : Fin 7

def twice (s : Fin 7) : Fin 7 := ⟨(2*s.val)%7, Nat.mod_lt _ (by decide)⟩

def west (x : Bank) : Bank :=
  let y := {x with hand:=x.hand+1, spare:=x.spare+3}
  if y.hand=y.inwards then
    {y with inwards:=y.spare, spare:=y.inwards, shade:=twice y.shade}
  else y

def east (again : Bool) (x : Bank) : Bank :=
  {x with inwards:=x.inwards-1, outwards:=x.outwards+(if again then 2 else 1),
          spare:=x.spare-(if again then 1 else 0)}

def turn (again : Bool) (x : Bank) : Bank :=
  {x with inwards:=x.outwards, outwards:=x.inwards,
          shade:=if again then twice x.shade else x.shade}

theorem speed (x v : Int) (l : -3≤v) (u : v≤3) :
    -1≤(x+v)/3-x/3 ∧ (x+v)/3-x/3≤1 ∧
    0≤(x+v)%3 ∧ (x+v)%3<3 := by omega

theorem coincide (x y : Int) : x=y ↔ x/3=y/3 ∧ x%3=y%3 := by omega

theorem update (x v : Int) :
    (x+v)/3=x/3+((x%3+v)/3) ∧ (x+v)%3=(x%3+v)%3 := by omega

def tint (j : Nat) : Fin 7 := ⟨2^j%7,Nat.mod_lt _ (by decide)⟩

def period (d j : Nat) := budget d (2^j)

def home (d j h : Nat) : Bank :=
  ⟨period d j,0,h,3*(h:Int)-period d j,tint j⟩

theorem nextTint (j : Nat) : twice (tint j)=tint (j+1) := by
  apply Fin.ext
  simp only [twice,tint,Nat.pow_succ,Nat.mul_comm _ 2]
  omega

theorem nextPeriod (d j : Nat) : period d (j+1)=2*period d j := by
  rw [period,period,Nat.pow_succ,Nat.mul_comm _ 2,rate]

theorem positive (d j : Nat) : 0<period d j := by
  have h := ForwardLocal.less d (Nat.two_pow_pos j)
  simpa only [budget,Nat.mul_zero] using h

variable {d j h k : Nat}

theorem carry (a : h<period d j) (b : h+1<period d k) (c : j≤k) :
    ∃ i, j≤i ∧ i≤k ∧ h+1<period d i ∧ west (home d j h)=home d i (h+1) := by
  by_cases e : h+1=period d j
  · have : j<k := by
      by_cases v : j=k
      · rw [v] at e;omega
      omega
    refine ⟨j+1,by omega,this,by rw [nextPeriod];omega,?_⟩
    simp [west,home,Int.ofNat_succ,show (h:Int)+1=period d j by omega,
      if_true,nextPeriod,nextTint,Int.natCast_mul,Bank.mk.injEq]
    omega
  refine ⟨j,Nat.le_refl _,c,by omega,?_⟩
  simp [west,home,Int.ofNat_succ,
    if_neg (show (h:Int)+1≠period d j by omega),Bank.mk.injEq]
  omega

def stride (again : Bool) (x : Bank) (n : Nat) : Bank :=
  {x with inwards:=x.inwards-n, outwards:=x.outwards+(if again then 2*(n:Int) else n),
          spare:=x.spare-(if again then (n:Int) else 0)}

theorem rest (e : Bool) (x : Bank) : stride e x 0=x := by
  cases e <;> simp [stride]

theorem tick (e : Bool) (x : Bank) (n : Nat) :
    stride e x (n+1)=east e (stride e x n) := by
  cases e <;> simp [stride,east] <;> omega

def raise (e : Bool) (j : Nat) := if e then j+1 else j

theorem exchange (d j h : Nat) (e : Bool) :
    turn e (stride e (home d j h) (period d j))=home d (raise e j) h := by
  cases e <;> simp [turn,stride,home,raise,nextTint,nextPeriod] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Trestle
