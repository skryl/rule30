import Rule30.PentaPursuitCross

/-! Application to the timed five-rule table. For each pair of
consecutive scheduled contacts, sufficiently long actual CM2
instances exclude a direct visit to both by one fixed-size reader.
This concerns the schedule, including its warmup portion. -/
namespace Rule30.Penta.Pursuit
open Observer (row)
open DoubleRelay.Bobbin.Universal (program number pack initial)
set_option Elab.async false
variable {N R M B j : Nat} {p : CTS.Program}

theorem size (c : Two.CM.Table) (s : Two.CM.State) :
    s.y≤(Pulse.input c s).length := by
  let p := Two.CM.program c
  let v := Two.CM.start c s
  let u := initial p v
  have a : 2^s.y≤13^s.y := Nat.pow_le_pow_left (by decide) _
  have b : 0<7^DoubleRelay.Bobbin.Universal.data p*11^s.x :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have q : s.y≤u.x := by
    change s.y≤(7^DoubleRelay.Bobbin.Universal.data p*11^s.x)*13^s.y*
      2^(3*v.pc.val)*3^0*5^0
    simp only [Nat.pow_zero,Nat.mul_one]
    have h := Nat.le_mul_of_pos_left (13^s.y) b
    have g := Nat.le_mul_of_pos_right
      (7^DoubleRelay.Bobbin.Universal.data p*11^s.x*13^s.y) (Nat.two_pow_pos (3*v.pc.val))
    have e := Nat.lt_two_pow_self (n:=s.y)
    exact Nat.le_trans (Nat.le_of_lt e) (Nat.le_trans a (Nat.le_trans h g))
  have g := Twin.fits u.x u.y
  let k := u.x+u.y+1
  have f : 0<10*Pulse.timing.F := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le
    (by decide : 0<527) Pulse.thick.frame)
  have r := Nat.le_mul_of_pos_left (Twin.capacity k) f
  change s.y≤(Twin.scheduled Pulse.timing u k).length
  rw [Twin.scheduled,Twin.delay,List.length_append,Twin.initial_length _ _ _ g]
  have e := Nat.lt_two_pow_self (n:=u.x)
  refine Nat.le_trans q (Nat.le_trans (Nat.le_of_lt e) (Nat.le_trans ?_ (Nat.le_trans r (Nat.le_add_left _ _))))
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) g)

def Contact (p : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State)
    (c : Cursor (row p (Pulse.input a s)) N R) (j : Nat) :=
  c.site (Pulse.time p a s j)=Pulse.site p a s j

def need (p : CTS.Program) (M B R j : Nat) :=
  M+B+6*Pulse.tick j+R+width p+9

theorem required (a : Two.CM.Table) (s : Two.CM.State)
    (c : Cursor (row p (Pulse.input a s)) N R)
    (memory : N≤2^M) (start : (c.ray 0).toNat+5≤2^B)
    (e : Contact p a s c j) (g : Contact p a s c (j+1)) :
    2*(Pulse.input a s).length<need p M B R j :=
  exactBits c (q:=Pulse.source) e g (Pulse.tick_grows j) memory start

theorem blocked (a : Two.CM.Table) (s : Two.CM.State)
    (c : Cursor (row p (Pulse.input a s)) N R)
    (memory : N≤2^M) (start : (c.ray 0).toNat+5≤2^B)
    (large : need p M B R j≤2*s.y) :
    ¬(Contact p a s c j ∧ Contact p a s c (j+1)) := by
  rintro ⟨e,g⟩
  have t := required a s c memory start e g
  have u := size a s
  omega

theorem instances (p : CTS.Program) (M B R j : Nat) (b : Bool) :
    let s : Two.CM.State := ⟨0,b.toNat,need p M B R j⟩
    let a := Two.CM.example3
    (Two.CM.Terminates a s ↔ b=true) ∧
    (∀N,N≤2^M → ∀c : Cursor (row p (Pulse.input a s)) N R,
      (c.ray 0).toNat+5≤2^B → ¬(Contact p a s c j ∧ Contact p a s c (j+1))) := by
  refine ⟨?_,fun _ g c h => blocked _ _ c g h (by dsimp only;omega)⟩
  rw [Two.CM.example3_result]
  cases b <;> decide

end Rule30.Penta.Pursuit
