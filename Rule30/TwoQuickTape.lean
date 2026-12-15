import Rule30.TwoQuick

/-!
The silent instructions are a prefix code. A zero delimiter uses
one hold. An unconditional debit uses two toggles. A conditional
debit inserts a hold between these toggles. An unbounded final
countdown toggles once per unit and tests the physical parity.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands

def countdown : Nat → Script
  | 0 => [check]
  | n+1 => turn::countdown n

def loans : Nat → Script → Script
  | 0,w => w
  | n+1,w => turn::hold::turn::loans n w

def plain : Nat → Script → Script
  | 0,w => w
  | n+1,w => turn::turn::plain n w

structure Stock where
  base : Nat
  bonus : Nat
  odd : bonus%2=1

def amount (v : Bool) (m e : Nat) := m + if v then 0 else e
def gain (v : Bool) (n : Nat) := if v then n else 3*n
def Stock.total (w : Stock) (v : Bool) := amount v w.base w.bonus

def ret (w : Stock) (m e : Nat) :=
  plain m (loans e (hold::countdown (w.bonus+w.base)))
def send (w : Stock) (n : Nat) := plain n (hold::ret w w.base w.bonus)
def stock (x y : Nat) : Stock := ⟨x+(y-1),2*x+1,by omega⟩
def body (x y : Nat) := send (stock x y) x
def script (x y : Nat) := toggle (decide (y=0))::body x y

theorem total (x y : Nat) (v : Bool) :
    (stock x y).total v=(y-1)+(!v).toNat+gain v x := by
  cases v <;> simp [Stock.total,stock,amount,gain] <;> omega

theorem gain_succ (v : Bool) (n : Nat) : gain v (n+1)=gain v n+1+2*(!v).toNat := by
  cases v <;> simp [gain] <;> omega

variable {r : Row} {v : Bool} {m e n : Nat} {w : Script}

theorem Ready.pair (a : Ready (turn::turn::w) v r) :
    Silent r 480 ∧ Ready w v (run r 480) := by
  obtain ⟨s,p⟩ := a.write
  obtain ⟨t,q⟩ := p.write
  rw [← run_add,Bool.not_not] at q
  exact ⟨s.add t,q⟩

theorem Ready.triple (a : Ready (turn::hold::turn::w) v r) :
    Silent r 720 ∧ Ready w v (run r 720) := by
  obtain ⟨s,p⟩ := a.write
  obtain ⟨u,g⟩ := p.wait
  obtain ⟨t,q⟩ := g.write
  rw [← run_add,← run_add,Bool.not_not] at q
  exact ⟨s.add (u.add t),q⟩

theorem Ready.plain (a : Ready (plain n w) v r) :
    Silent r (480*n) ∧ Ready w v (run r (480*n)) := by
  induction n generalizing r with
  | zero => exact ⟨fun _ l => False.elim (by omega),a⟩
  | succ n ih =>
    obtain ⟨s,q⟩ := Ready.pair a
    obtain ⟨h,f⟩ := ih q
    rw [show 480*(n+1)=480+480*n by omega,run_add]
    exact ⟨s.add h,f⟩

theorem Ready.loans (a : Ready (loans e w) v r) :
    Silent r (720*e) ∧ Ready w v (run r (720*e)) := by
  induction e generalizing r with
  | zero => exact ⟨fun _ l => False.elim (by omega),a⟩
  | succ e ih =>
    obtain ⟨s,q⟩ := Ready.triple a
    obtain ⟨h,f⟩ := ih q
    rw [show 720*(e+1)=720+720*e by omega,run_add]
    exact ⟨s.add h,f⟩

def odd (n : Nat) := decide (n%2=1)

theorem odd_succ (i : Nat) : odd (i+1)=(!odd i) := by
  apply Bool.eq_iff_iff.mpr
  simp [odd]
  omega

theorem Ready.final (a : Ready (countdown (m+n)) v r) :
    Silent r (240*m) ∧ Ready (countdown n) (v ^^ odd m) (run r (240*m)) := by
  induction m generalizing r v with
  | zero =>
    rw [Nat.zero_add] at a
    rw [show odd 0=false by decide,Bool.xor_false]
    exact ⟨fun _ l => False.elim (by omega),a⟩
  | succ m ih =>
    rw [Nat.succ_add,countdown] at a
    obtain ⟨s,q⟩ := a.write
    obtain ⟨h,f⟩ := ih q
    rw [show 240*(m+1)=240+240*m by omega,run_add,odd_succ,
      show (v ^^ !odd m)=(!v ^^ odd m) by cases v <;> cases odd m <;> rfl]
    exact ⟨s.add h,f⟩

theorem Ready.end_test (a : Ready (countdown n) v r) :
    r 7=v ∧ r 9=v ∧ run r 11 0=decide (n=0) := by
  refine ⟨a.read.1,a.read.2,?_⟩
  cases n <;> rw [countdown] at a <;> exact a.op.1

theorem Ready.pulse (a : Ready (countdown n) v r) (t : Nat) :
    watch.fires (run r t) ↔ t=240*n+77 ∧ v=odd n := by
  obtain ⟨s,q⟩ := Ready.final (m:=n) (n:=0) a
  by_cases l : t<240*n
  · exact iff_of_false (s _ l) (by omega)
  rw [show t=240*n+(t-240*n) by omega,run_add,q.finish]
  exact and_congr (by omega) (by cases v <;> cases odd n <;> decide)

end Rule30.Two.Quick
