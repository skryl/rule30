import Rule30.CompassSwitchFeedback

/-!
Five data and scratch cells below a returning 27-cell program.
The two bits C and D encode the register A. W receives the exact
zero flag, E is clear at the read, and P receives the conditional
toggle. Its new value is present at the next launch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Ruler
open Switch (Strip)
open Four (sweep)
open Plan.Packed (join join_left join_right)

structure Port where
  c : Bool
  d : Bool
  p : Bool
  deriving DecidableEq, Repr

def program := 0x4b1c601
def Port.a (u : Port) := u.c.toNat+2*u.d.toNat
def Port.zero (u : Port) := !(u.c || u.d)
def Port.next (u : Port) := Port.mk (!u.c) (u.d ^^ !u.c) (u.p ^^ u.zero)
def Port.code (u : Port) := program*32+16*u.c.toNat+8*u.d.toNat+u.p.toNat
def Port.ext (u : Port) (h : Bool) := join 1 1 h.toNat u.code
def Port.second (u : Port) (h : Bool) := !(sweep 1 (u.ext h) 23).testBit 0

theorem Port.all (p : Port → Prop) (h : ∀ c d b, p ⟨c,d,b⟩) (u : Port) : p u := by
  cases u
  exact h ..

theorem Port.flag (u : Port) : u.zero=decide (u.a=0) := by
  revert u
  apply Port.all
  decide +kernel

theorem Port.subtract (u : Port) : u.next.a=(u.a+3)%4 := by
  revert u
  apply Port.all
  decide +kernel

private theorem Port.values (u : Port) :
    u.code.testBit 4=u.c ∧ u.code.testBit 3=u.d ∧ u.code.testBit 2=false ∧
    u.code.testBit 1=false ∧ u.code.testBit 0=u.p := by
  revert u
  apply Port.all
  decide +kernel

set_option maxRecDepth 3000 in
private theorem Port.clock (u : Port) : sweep 1 u.code 64=u.next.code := by
  revert u
  apply Port.all
  decide +kernel

set_option maxRecDepth 3000 in
private theorem Port.command (u : Port) :
    let v := sweep 1 u.code 47
    v.testBit 2=u.zero ∧ v.testBit 1=false ∧ v.testBit 0=u.p := by
  revert u
  apply Port.all
  decide +kernel

set_option maxRecDepth 3000 in
private theorem Port.carry (u : Port) : ∀ h,
    (!(sweep 1 (u.ext h) 87).testBit 0)=(u.second h ^^ (u.zero && !u.p)) := by
  revert u
  apply Port.all
  decide +kernel

def Live (x : Row) (u : Port) := Strip x 22 u.code
def second (x : Row) := !frame x 23 21

variable {x : Row} {u : Port}

theorem Live.initial (h : Live x u) :
    x 26=u.c ∧ x 25=u.d ∧ x 24=false ∧ x 23=false ∧ x 22=u.p := by
  obtain ⟨a,b,c,d,e⟩ := u.values
  exact ⟨(h 4).trans a,(h 3).trans b,(h 2).trans c,(h 1).trans d,(h 0).trans e⟩

theorem Live.extend (h : Live x u) : Strip x 21 (u.ext (x 21)) := by
  intro i
  rw [Port.ext]
  by_cases l : i<1
  · have a := join_left (L:=1) (j:=0) (x:=(x 21).toNat) (y:=u.code) (by decide) l
    rw [show i=0 by omega] at a ⊢
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at a
    rw [a,show (21:Int)+↑(0:Nat)=21 by omega]
    cases x 21 <;> decide
  have a := join_right (L:=1) (j:=0) (n:=1) (i:=i) (x:=(x 21).toNat) (y:=u.code) (by omega)
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at a
  rw [a,show (21:Int)+i=22+↑(i-1:Nat) by omega,h]

theorem Live.flag (h : Live x u) :
    frame x 47 24=u.zero ∧ frame x 47 23=false ∧ frame x 47 22=u.p := by
  have a := Strip.after h 47
  obtain ⟨r,s,t⟩ := u.command
  exact ⟨(a 2).trans r,(a 1).trans s,(a 0).trans t⟩

theorem Live.write (h : Live x u) :
    frame x 48 22=(u.p ^^ u.zero) := by
  obtain ⟨a,b,c⟩ := h.flag
  rw [show 48=47+1 by decide,add,Rotor.tick,
    show (22:Int)+1=23 by decide,show (22:Int)+2=24 by decide,a,b,c]
  simp [localRule]

theorem Live.next (h : Live x u) : Live (frame x 64) u.next := by
  have g := Strip.after h 64
  rwa [u.clock] at g

theorem Live.second (h : Live x u) :
    Borrow.second (frame x 64)=(Borrow.second x ^^ (u.zero && !u.p)) := by
  have a : frame x 23 21=(sweep 1 (u.ext (x 21)) 23).testBit 0 := h.extend.after 23 0
  have b : frame x 87 21=(sweep 1 (u.ext (x 21)) 87).testBit 0 := h.extend.after 87 0
  rw [Borrow.second,← add,show 64+23=87 by decide,b,u.carry,Borrow.second,a]
  rfl

theorem Live.consume (h : Live x u) :
    frame x 64 22=frame x 48 22 ∧ frame x 64 23=false ∧ frame x 64 24=false ∧
      frame x 111 22=frame x 48 22 ∧ frame x 111 24=decide (u.next.a=0) := by
  obtain ⟨_,_,a,b,c⟩ := h.next.initial
  obtain ⟨d,_,e⟩ := h.next.flag
  rw [show 111=64+47 by decide,add,d,u.next.flag,e,c,h.write]
  exact ⟨rfl,b,a,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Borrow
