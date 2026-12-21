import Rule30.TrackSpoolSpindlePortalRoute

/-!
When two adjacent digits are selected, the moving release chooses
between OR and NAND. The result is XORed into the next raw storage
cell. The intermediate row exposes all three operands to the last
Rule 30 update.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Logic

def word (a b c h : Bool) := c.toNat + 2*b.toNat + 4*a.toNat + 0x18000 +
  (if h then 0 else 0x40000)
def middle (a b c h : Bool) := (c ^^ (a==b)).toNat + 2*(a ^^ b).toNat +
  4*(a ^^ (!h)).toNat
def gate (a b c h : Bool) := c ^^ (if h then !(a && b) else a || b)

theorem table (a b c h : Bool) :
    Packet.agree 3 (Packet.evolve (word a b c h) 8) (middle a b c h) ∧
    Packet.agree 1 (Packet.evolve (word a b c h) 9) (gate a b c h).toNat ∧
    Packet.agree 17 (Packet.evolve (word a b c h) 1 ^^^ 2^16)
      (Packet.evolve (word a b c (!h)) 1) := by
  cases a <;> cases b <;> cases c <;> cases h <;> decide +kernel

variable {x : Row} {a b c h : Bool}

theorem showMiddle (u : Packet.Has x (-17) 19 (word a b c h)) :
    Ruler.frame x 8 (-17)=(c ^^ (a==b)) ∧
    Ruler.frame x 8 (-16)=(a ^^ b) ∧ Ruler.frame x 8 (-15)=(a ^^ (!h)) := by
  have p := (u.after (m:=3) 8 (by decide)).replace (by decide) (table a b c h).1
  have e : (middle a b c h).testBit 0=(c ^^ (a==b)) ∧
      (middle a b c h).testBit 1=(a ^^ b) ∧ (middle a b c h).testBit 2=(a ^^ (!h)) := by
    cases a <;> cases b <;> cases c <;> cases h <;> decide
  exact ⟨(p 0 (by decide)).symm.trans e.1,(p 1 (by decide)).symm.trans e.2.1,
    (p 2 (by decide)).symm.trans e.2.2⟩

theorem result (u : Packet.Has x (-17) 19 (word a b c h)) :
    Ruler.frame x 9 (-17)=gate a b c h := by
  have p := (u.after (m:=1) 9 (by decide)).replace (by decide) (table a b c h).2.1
  apply (p 0 (by decide)).symm.trans
  cases gate a b c h <;> rfl

theorem altered (u : Packet.Has x (-17) 19 (word a b c h)) :
    Packet.Has (Signal.alter x) (-17) 17 (Packet.evolve (word a b c (!h)) 1) := by
  have p := u.after (m:=17) 1 (by decide)
  refine Packet.Has.replace (n:=17) ?_ (by decide) (table a b c h).2.2
  intro i e
  rw [Nat.testBit_xor,Nat.testBit_two_pow,p i e,Signal.alter,Signal.emitted,
    Ruler.frame,Ruler.frame]
  by_cases z : i=16
  · subst i
    rw [if_pos (by decide),decide_eq_true (by decide),Bool.xor_true]
    rfl
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  congr 1;omega

theorem effect (u : Packet.Has x (-17) 19 (word a b c h)) :
    Signal.trial x 8 (-17)=gate a b c (!h) ∧
    (Signal.trial x 8 (-17)≠Ruler.frame x 9 (-17) ↔ a=b) := by
  have p := ((altered u).after (m:=1) 8 (by decide)).replace (m:=1)
    (b:=(gate a b c (!h)).toNat) (by decide) (table a b c (!h)).2.1
  have t : Signal.trial x 8 (-17)=gate a b c (!h) := by
    apply (p 0 (by decide)).symm.trans
    cases gate a b c (!h) <;> rfl
  rw [t,result u]
  cases a <;> cases b <;> cases c <;> cases h <;> decide

end Logic

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
