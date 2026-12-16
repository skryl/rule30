import Rule30.QueueDialCommonPaths

/-!
Four further fixed moving cells select one of sixteen repetitions
of the 58-cell strip. The table contains eight four-bit constants.
The detector takes only its present row as input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
open Vote (Bits)
open Ruler (frame)

def fine := Shift.clock (Tri.base anchor) warm 0 1 (by decide) 733
def cycle := 2^26

abbrev Quad := Bool × Bool × Bool × Bool

def digits (x : Row) : Quad :=
  (x (fine.tap 18),x (fine.tap 19),x (fine.tap 20),x (fine.tap 21))

def book (v : Bits) : Quad := digits (frame core.x (launch v))

def qualify (key : Bits → Quad) (x : Row) :=
  armed x && (digits x==key (read x))

def flag (x : Row) := qualify book x && (read x).result

private theorem lift (c : Fast.Clock) {m n j : Nat}
    (q : m%2^j=n%2^j) (h : c.row m (c.tap j)=c.row n (c.tap j)) :
    m%2^(j+1)=n%2^(j+1) := by
  let a := 2^j
  let u := m%a
  let k := m/a
  let l := n/a
  have p : m=u+2^j*k := (Nat.mod_add_div m a).symm
  have r : n=u+2^j*l := by unfold u a l;rw [q,Nat.mod_add_div]
  rw [p,r,c.stride,c.stride] at h
  have t : k%2=l%2 := by
    by_cases b : k%2=1 <;> by_cases d : l%2=1
    · omega
    · simp [b,d] at h
    · simp [b,d] at h
    omega
  have g (s : Nat) :
      (u+2^j*s)%2^(j+1)=(u+2^j*(s%2))%2^(j+1) := by
    have z : u+2^j*s=u+2^j*(s%2)+2^(j+1)*(s/2) := by
      rw [Nat.pow_succ,Nat.mul_assoc (2^j),Nat.add_assoc,←Nat.mul_add,Nat.mod_add_div]
    rw [z,Nat.add_mul_mod_self_left]
  rw [p,r,g k,g l,t]

private theorem digit {m n j : Nat} (u : j<22)
    (q : m%2^22=n%2^22) :
    fine.row m (fine.tap j)=fine.row n (fine.tap j) := by
  have h := (fine.residue m n 22).mpr q
  exact (fine.band _ _ _).mp h _ (fine.decreasing u) (by unfold Fast.Clock.tap;omega)

private theorem finer {m n : Nat} (q : m%2^18=n%2^18) :
    digits (fine.row m)=digits (fine.row n) ↔ m%2^22=n%2^22 := by
  simp only [digits,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact lift fine (lift fine (lift fine (lift fine q a) b) c) d
  intro h
  exact ⟨digit (by decide) h,digit (by decide) h,digit (by decide) h,digit (by decide) h⟩

private theorem resolve {m n : Nat} (h : m%span=n%span) (g : m%16=0) :
    digits (frame core.x m)=digits (frame core.x n) ↔ m%cycle=n%cycle := by
  have a (t : Nat) : fine.row t=frame core.x (16*t) := rfl
  unfold span at h
  unfold cycle
  have q : (m/16)%2^18=(n/16)%2^18 := by omega
  have f := finer q
  rw [a,a,show 16*(m/16)=m by omega,show 16*(n/16)=n by omega] at f
  rw [f]
  omega

theorem timesAll (t : Nat) :
    qualify book (frame core.x t)=true ↔ ∃v : Bits,launch v%cycle=t%cycle := by
  rw [qualify,Bool.and_eq_true,beq_iff_eq,schedule]
  constructor
  · rintro ⟨⟨v,h⟩,u⟩
    rw [decoded v t h,book] at u
    exact ⟨v,(resolve h (by unfold launch;omega)).mp u.symm⟩
  rintro ⟨v,h⟩
  have g : launch v%span=t%span := by unfold cycle at h;unfold span;omega
  refine ⟨⟨v,g⟩,?_⟩
  rw [decoded v t g,book]
  exact ((resolve g (by unfold launch;omega)).mpr h).symm

theorem alarms (t : Nat) :
    flag (frame core.x t)=true ↔
    ∃v : Bits,launch v%cycle=t%cycle ∧ Halts CTS.next CTS.halted (Tri.start v) := by
  rw [flag,Bool.and_eq_true,timesAll]
  have liftBack (v : Bits) (e : launch v%cycle=t%cycle) :
      read (frame core.x t)=v := decoded v _ (by unfold span;unfold cycle at e;omega)
  constructor
  · rintro ⟨⟨v,e⟩,q⟩
    rw [liftBack v e] at q
    exact ⟨v,e,(Tri.verdict v).mpr q⟩
  rintro ⟨v,e,q⟩
  exact ⟨⟨v,e⟩,by rw [liftBack v e];exact (Tri.verdict v).mp q⟩

theorem bounded (v : Bits) : launch v<cycle := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem first (v : Bits) (t : Nat) :
    (qualify book (frame core.x t)=true ∧ read (frame core.x t)=v) ↔
    ∃i : Nat,t=launch v+cycle*i := by
  rw [timesAll]
  constructor
  · rintro ⟨⟨w,e⟩,g⟩
    rw [decoded w t (by unfold span;unfold cycle at e;omega)] at g
    cases g
    rw [Nat.mod_eq_of_lt (bounded v)] at e
    exact ⟨t/cycle,by rw [e,Nat.mod_add_div]⟩
  rintro ⟨i,rfl⟩
  exact ⟨⟨v,(Nat.add_mul_mod_self_left ..).symm⟩,decoded v _ (by
    unfold cycle span
    rw [show 2^26*i=2^22*(16*i) by omega,Nat.add_mul_mod_self_left])⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
