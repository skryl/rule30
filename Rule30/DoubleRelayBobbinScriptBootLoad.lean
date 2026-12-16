import Rule30.DoubleRelayBobbinScriptBootProgram

/-! A physical sequence of ordinary script instructions reads each digit and computes twice the previous register plus that bit, using Z as temporary storage. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Boot

set_option Elab.async false

def atAxis (d : Bool) (q : Label) (n other z : Nat) (t : Tape) : Config Label :=
  if d then ⟨q,other,n,z,t⟩ else ⟨q,n,other,z,t⟩

theorem double (bs : Tape) (d : Bool) (n other z : Nat) (t : Tape) :
    Travel bs (atAxis d (.shift d) n other z t)
      (atAxis d (.drain d) 0 other (2*n+z) t) := by
  induction n generalizing z with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact ⟨1,by decide,by cases d <;> rfl⟩
  | succ n ih =>
    have a : Travel bs (atAxis d (.shift d) (n+1) other z t)
        (atAxis d (.shift d) n other (z+2) t) :=
      ⟨3,by decide,by cases d <;> rfl⟩
    rw [show 2*(n+1)+z=2*n+(z+2) by omega]
    exact a.trans (ih _)

theorem refill (bs : Tape) (d : Bool) (n other z : Nat) (t : Tape) :
    Travel bs (atAxis d (.drain d) n other z t)
      (atAxis d (.test d) (n+z) other 0 t) := by
  induction z generalizing n with
  | zero => exact ⟨1,by decide,by cases d <;> rfl⟩
  | succ z ih =>
    have a : Travel bs (atAxis d (.drain d) n other (z+1) t)
        (atAxis d (.drain d) (n+1) other z t) :=
      ⟨2,by decide,by cases d <;> rfl⟩
    rw [show n+(z+1)=n+1+z by omega]
    exact a.trans (ih _)

theorem digit (bs : Tape) (d b : Bool) (n other : Nat) (t : Tape) :
    Travel bs (atAxis d (.test d) n other 0 (true::b::t))
      (atAxis d (.test d) (2*n+b.toNat) other 0 t) := by
  have a : Travel bs (atAxis d (.test d) n other 0 (true::b::t))
      (atAxis d (.shift d) n other b.toNat t) := by
    cases b
    · exact ⟨2,by decide,by cases d <;> rfl⟩
    exact ⟨3,by decide,by cases d <;> rfl⟩
  have l := refill bs d 0 other (2*n+b.toNat) t
  rw [Nat.zero_add] at l
  exact a.trans ((double ..).trans l)

theorem binary (bs : Tape) (d : Bool) (n other : Nat) (w t : Tape) :
    Travel bs (atAxis d (.test d) n other 0 (field w t))
      (atAxis d (next d) (value n w) other 0 t) := by
  induction w generalizing n with
  | nil => exact ⟨1,by decide,by cases d <;> rfl⟩
  | cons b w ih =>
    rw [field,value]
    exact (digit ..).trans (ih _)

theorem address (bs : Tape) (x y z k : Nat) (t : Tape) :
    Travel bs ⟨.address,x,y,z,Script.field k t⟩ ⟨.run .seek,x,y,z+k,t⟩ := by
  induction k generalizing z with
  | zero => exact ⟨1,by decide,rfl⟩
  | succ k ih =>
    have a : Travel bs ⟨.address,x,y,z,Script.field (k+1) t⟩
        ⟨.address,x,y,z+1,Script.field k t⟩ := ⟨2,by decide,rfl⟩
    rw [show z+(k+1)=z+1+k by omega]
    exact a.trans (ih _)

theorem load (x y k : Nat) (t : Tape) :
    let bs := attach x y k t
    Travel bs (start bs) ⟨.run .seek,x,y,k,t⟩ := by
  let bs := attach x y k t
  have a := binary bs false 0 0 (digits x) (field (digits y) (Script.field k t))
  have b := binary bs true 0 x (digits y) (Script.field k t)
  have c := address bs x y 0 k t
  rw [decode] at a b
  rw [Nat.zero_add] at c
  exact a.trans (b.trans c)

end Rule30.DoubleRelay.Bobbin.Script.Boot
