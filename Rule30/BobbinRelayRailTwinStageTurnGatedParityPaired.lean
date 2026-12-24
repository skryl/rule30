import Rule30.BobbinRelayRailTwinStageTurnGatedParityPrograms

/-!
All four input pairs fire at a common date and a common site. The p operand can lie
at any earlier d slot. The final two complementary d slots set b independently.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def pattern (m h : Nat) (p b : Bool) : Bits := fun j =>
  if j<2*m+2 then if j=h then p else true else if j=2*m+2 then b else !b

def demo (m h : Nat) (p b : Bool) :=
  initial false (commands (pattern m h p b)) (2*m+4)

variable {m h : Nat}

theorem prefixCount (m h : Nat) (p b : Bool) (j : Nat) (l : j≤2*m+2) :
    weight (pattern m h p b) j=if h<j then j-1+p.toNat else j := by
  induction j with
  | zero => rw [weight,if_neg (by omega)]
  | succ j ih =>
    rw [weight,ih (by omega)]
    have e : pattern m h p b j=(if j=h then p else true) := if_pos (by omega)
    rw [e]
    split <;> split <;> split <;> (try simp only [Bool.toNat_true]) <;> omega

theorem final (l : h<2*m+2) (p b : Bool) :
    result false (commands (pattern m h p b)) (2*m+4)=⟨2*m+2+p.toNat,b⟩ := by
  let u := pattern m h p b
  have z : u (2*m+2)=b := by simp [u,pattern]
  have v : u (2*m+3)=(!b) := by simp [u,pattern]
  have q := prefixCount m h p b (2*m+2) (Nat.le_refl _)
  rw [if_pos l] at q
  have g : weight u (2*m+4)=2*m+2+p.toNat := by
    rw [weight,weight,z,v]
    unfold u
    rw [q]
    cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true] <;> omega
  exact (total false u (2*m+3)).trans (by rw [v,g,Bool.not_not])

theorem paired (l : h<2*m+2) (p b : Bool) :
    Switch (demo m h p b) (5527+2760*m) (-2370-1156*(m:Int)) (carry p b) := by
  have g := transfer (valid false (pattern m h p b) (2*m+4))
  simp only [count,final l] at g
  let r := 91*(2*m+4)+(2*m+2+p.toNat)
  have y : odd r=p := by
    unfold odd r
    cases p <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> simp <;> omega
  have t : date r=5527+2760*m := by
    unfold date r
    cases p <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have a : address (2*m+4) r= -2370-1156*(m:Int) := by
    rw [address,t,cut]
    omega
  rw [a,t,y] at g
  exact g

theorem sameSite (l : h<2*m+2) (p b : Bool) :
    Rule30.run (demo m h p b) (5527+2760*m) (-2370-1156*(m:Int)+1)=carry p b ∧
    Rule30.run (demo m h p b) (5527+2760*m+2) (-2370-1156*(m:Int))=(p || b) := by
  have g := paired l p b
  exact ⟨g.1.2.2.1,g.2.2.2.1.trans (by simp [carry])⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
