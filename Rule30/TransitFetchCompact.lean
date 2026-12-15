import Rule30.TransitFetchCheck
import Rule30.FrontPass

/-!
A small directly replayable row compares two literal data inputs
twice, with the original and then the updated selector. The same
two calls recur indefinitely. All operands and program bits are
independent of the initial selector and the toggle control.
-/
namespace Rule30.Transit.Fetch.Compact
open Ruler (frame)
open Rotor.Front (Packed evolve)

def control : Nat := 0x40000001

def word (c : Check) (a b : Bool) :=
  control*64+32*a.toNat+16*b.toNat+4*c.q.toNat+2*c.p.toNat+c.d.toNat

def seed (c : Check) (a b : Bool) : Row := fun j =>
  if j< -6 then false else (word c a b).testBit (j+6).toNat

def pass := 4096*2^6

private theorem checked :
    ∀ d p q a b u : Bool,
      let z := evolve (word ⟨d,p,q⟩ a b) (if u then 16 else 0)
      z.testBit 0=d ∧ z.testBit 1=p ∧ z.testBit 2=q ∧ z.testBit 3=false ∧
      z.testBit 4=(b ^^ (u && a)) ∧ z.testBit 5=a := by decide +kernel

private theorem refill : evolve control 4096=control := by decide +kernel

variable (c : Check) (a b : Bool)

theorem packed : Packed (seed c a b) (-6) (word c a b) := by
  intro i
  rw [seed,if_neg (by omega),show ((-6:Int)+i+6).toNat=i by omega]

theorem tail : Packed (seed c a b) 0 control := by
  have eq : word c a b >>> 6=control := by
    obtain ⟨d,p,q⟩ := c
    cases d <;> cases p <;> cases q <;> cases a <;> cases b <;> decide
  intro i
  rw [←eq,Nat.testBit_shiftRight,show (0:Int)+i= -6+↑(6+i:Nat) by omega]
  exact packed c a b _


theorem returns (r t : Nat) (j : Int) (l : -6≤j) :
    frame (seed c a b) (r*pass+t) j=frame (seed c a b) t j := by
  let x := seed c a b
  have s := tail c a b
  have f : Packed (frame x 4096) 0 control := by
    have g := s.after 4096
    rw [refill] at g
    exact g
  have e (k : Int) (h : k<0) :
      Cascade.frame x (-1) (0+4096) k=Cascade.frame x (-1) 0 k := by
    have d := (f (-1-k).toNat).trans (s (-1-k).toNat).symm
    rw [show (0:Int)+(-1-k).toNat= -1-k by omega] at d
    change run x 4096 (-1+↑(4096:Nat)-k)=x (-1-k)
    rw [show (-1:Int)+↑(4096:Nat)-k= -1-k+↑(4096:Nat) by omega]
    exact d
  induction r with
  | zero => rw [Nat.zero_mul,Nat.zero_add]
  | succ r ih =>
    have d := Cascade.repeat_from_tail x (-1) 0 4096 e 6 (r*pass+t) (-1-j) (by omega)
    rw [Nat.zero_add,Cascade.frame,Cascade.frame] at d
    rw [Nat.succ_mul,Nat.add_right_comm,←ih]
    unfold frame
    change run x (_+pass) _=run x _ _
    have shift (n : Nat) : (-1:Int)+↑n-(-1-j)=j+↑n := by omega
    rw [shift,shift] at d
    exact d

theorem visit (r : Nat) (u : Bool) :
    let y := frame (seed c a b) (r*pass+(if u then 16 else 0))
    y (-1)=a ∧ y (-2)=(b ^^ (u && a)) ∧ c.Trace y ∧
      frame y 2 (-6)=c.update (b ^^ (u && a)) := by
  let t : Nat := if u then 16 else 0
  let y := frame (seed c a b) (r*pass+t)
  have g (i : Nat) : y (-6+i)=(evolve (word c a b) t).testBit i :=
    (returns c a b r t _ (by omega)).trans ((packed c a b).after t i)
  have h := checked c.d c.p c.q a b u
  have f : c.In y :=
    ⟨(g 0).trans h.1,(g 1).trans h.2.1,(g 2).trans h.2.2.1,(g 3).trans h.2.2.2.1⟩
  have b' : y (-2)=(b ^^ (u && a)) := (g 4).trans h.2.2.2.2.1
  have s := applyCheck f
  exact ⟨(g 5).trans h.2.2.2.2.2,b',s,s.2.2.2.2.trans (congrArg c.update b')⟩

end Rule30.Transit.Fetch.Compact
