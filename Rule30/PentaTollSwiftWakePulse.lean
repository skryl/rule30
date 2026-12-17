import Rule30.PentaTollSwiftWakeThirdResult

/-!
A zero immediately west of a stored bit turns the update into
XOR. A high incoming pulse can be suppressed in a comparison
orbit. One tick later the lower side has restored itself, the
separator is temporarily high and the stored bit is opposite.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1900000

def Held (x : Row) (j : Int) := ∀ t,ray x t (j-1)=false
def Arrives (x : Row) (j : Int) := Held x j ∧ x (j-2)=true
def drop (x : Row) (j : Int) := invert x (j-2)

variable {x : Row} {j : Int}

theorem Held.equal (g : Held x j) (t : Nat) : ray x t (j-3)=ray x t (j-2) := by
  have h := g (t+1)
  rw [advance,show j-1-2=j-3 by omega,show j-1-1=j-2 by omega,g t,localRule,Bool.or_false] at h
  exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ h

theorem Held.write (g : Held x j) (t : Nat) :
    ray x (t+1) j=(ray x t (j-2) ^^ ray x t j) := by
  rw [advance,g t];rfl

theorem Arrives.west (p : Arrives x j) :
    Agree (j-2) (ray (drop x j) 1) (ray x 1) := by
  have e := p.1.equal 0
  rw [origin,p.2] at e
  intro i l
  rw [advance,advance,origin,origin]
  by_cases q : i=j-2
  · subst i
    simp [drop,invert,show j-2-2≠j-2 by omega,show j-2-1≠j-2 by omega,
      show j-2-1=j-3 by omega,show j-3≠j-2 by omega,e,localRule]
  simp [drop,invert,q,show i-2≠j-2 by omega,show i-1≠j-2 by omega]

theorem Arrives.reload (p : Arrives x j) :
    ray (drop x j) 1 (j-1)=true ∧ ray (drop x j) 1 j=x j ∧ ray x 1 j=(!x j) := by
  have a := p.1 0
  have e := p.1.equal 0
  rw [origin] at a
  rw [origin,p.2] at e
  rw [advance,advance,advance,origin,origin,show j-1-2=j-3 by omega,show j-1-1=j-2 by omega]
  simp [drop,invert,show j-3≠j-2 by omega,show j-1≠j-2 by omega,
    show j≠j-2 by omega,a,e,p.2,localRule]

theorem Arrives.step (p : Arrives x j) (t : Nat) (l : 1≤t) :
    let u := ray x t (j-2)
    let y := ray (drop x j)
    y (t+1) (j-1)=(u ^^ (u || y t (j-1))) ∧
    y (t+1) j=(u ^^ (y t (j-1) || y t j)) := by
  have h := p.west.after (t-1)
  rw [←Carrier.add,←Carrier.add,show 1+(t-1)=t by omega] at h
  dsimp only
  rw [advance,advance,show j-1-2=j-3 by omega,show j-1-1=j-2 by omega,
    h _ (by omega),h _ (by omega),p.1.equal t]
  exact ⟨rfl,rfl⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
