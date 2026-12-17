import Rule30.PentaTollSwiftWakeRingPacked

/-!
Two uses of a stored digit ten ticks apart. The natural runs have
A = 1 with B = 0 or 1. In a separate comparison, reversing only
the generated site −607 at tick 722 exchanges both subsequent XOR
controls, both outputs, and both unmasked stationary alarm samples.
Earlier alarms are possible and these samples do not define a halt.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring.Example
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

def turn (h : Bool) := 1010+10*h.toNat
def upper (h : Bool) := (-872:Int)-10*↑h.toNat
def arrival (h : Bool) := 1875+20*h.toNat

def pattern (x : Nat → Row) (h : Bool) :=
  let t := turn h
  let r := upper h
  (x t (r-23),x t (r-2),x t (r-1),x t r,x (t+1) (r-1),channels (x (arrival h)) 0)

def expected (v h : Bool) := (v,v,false,h,v ^^ h,false,v ^^ h)

theorem table : ∀ b m : Bool,peek b m 722 (-607)=(!(b ^^ m)) ∧
    ∀ h : Bool,pattern (peek b m) h=expected (b ^^ m) h := by
  intro b m
  constructor
  · cases b <;> cases m <;> decide +kernel
  intro h
  cases b <;> cases m <;> cases h <;> decide +kernel

theorem source (b m : Bool) : played b m 722 (-607)=(!(b ^^ m)) := by
  rw [←accurate b m _ _ (by decide) (by decide) (by decide)]
  exact (table b m).1

theorem measurements (b m h : Bool) : pattern (played b m) h=expected (b ^^ m) h := by
  have g := (table b m).2 h
  unfold pattern channels at g
  dsimp only at g
  have e : turn h=1010 ∧ upper h= -872 ∧ arrival h=1875 ∨
      turn h=1020 ∧ upper h= -882 ∧ arrival h=1895 := by cases h <;> decide
  have gate (i : Int) (l : upper h-23≤i) (r : i≤upper h) :
      peek b m (turn h) i=played b m (turn h) i :=
    accurate b m _ _ (by omega) (by omega) (by omega)
  have tap (i : Int) (l : -9≤i) (r : i≤0) :
      peek b m (arrival h) i=played b m (arrival h) i :=
    accurate b m _ _ (by omega) (by omega) (by omega)
  rw [gate _ (by omega) (by omega),gate _ (by omega) (by omega),
    gate _ (by omega) (by omega),gate _ (by omega) (by omega),
    accurate b m _ _ (by omega) (by omega) (by omega),
    tap _ (by omega) (by omega),tap _ (by omega) (by omega),
    tap _ (by omega) (by omega),tap _ (by omega) (by omega)] at g
  exact g

theorem truth (b m h : Bool) :
    let v := b ^^ m
    let x := played b m
    let t := turn h
    let r := upper h
    x 722 (-607)=(!v) ∧ x t (r-23)=v ∧ x t (r-2)=v ∧ x t (r-1)=false ∧
    x t r=h ∧ x (t+1) (r-1)=(v ^^ h) ∧ channels (x (arrival h)) 0=(false,v ^^ h) ∧
      (alarm (x (arrival h)) 0 ↔ v≠h) := by
  obtain ⟨l,c,z,w,f,a,d⟩ := (show _ from by
    have g := measurements b m h
    simp only [pattern,expected,Prod.mk.injEq,channels] at g
    exact g)
  refine ⟨source b m,l,c,z,w,f,Prod.ext a d,?_⟩
  have eq : channels (played b m (arrival h)) 0=(false,(b ^^ m) ^^ h) := Prod.ext a d
  exact (show ∀ (x : Row) (v h : Bool),channels x 0=(false,v ^^ h) →
      (alarm x 0 ↔ v≠h) from by
    intro x v h
    simp only [alarm,mismatch,channels,Prod.mk.injEq]
    cases v <;> cases h <;> cases x 0 <;> cases x (0-8) <;>
      cases x (0-1) <;> cases x (0-1-8) <;> decide) _ _ _ eq

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring.Example
