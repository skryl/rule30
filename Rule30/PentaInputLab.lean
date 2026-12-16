import Rule30.PentaInputWire
import Rule30.PentaTernSource

/-! Laboratory coordinates for Cord's 39-tick blocks.
All sites and ticks except the specified assignment follow Rule 30. -/
namespace Rule30.Penta.Slant.Difference.Input.Lab
set_option Elab.async false

def base (x : Row) (a : Bits) : Nat → Row
  | 0 => x
  | k+1 => Cord.step (base x a k) (.early (a k))

def site (k : Nat) : Int := -18*↑k-1
def rack (x : Row) (a : Bits) (k : Nat) := Cord.set (base x a k) (a k)
def field (x : Row) (a : Bits) : Film := fun t i =>
  run (rack x a (t/39)) (t%39) (i+18*↑(t/39))

variable (x : Row) (a : Bits)

theorem view (k t : Nat) (l : t<39) (i : Int) :
    field x a (39*k+t) i=run (rack x a k) t (i+18*↑k) := by
  rw [field,show (39*k+t)/39=k by omega,show (39*k+t)%39=t by omega]

theorem assigned (k : Nat) : field x a (39*k) (site k)=a k := by
  rw [←Nat.add_zero (39*k),view _ _ _ _ (by decide),run,rack,Cord.set,
    if_pos (by unfold site;omega)]

theorem tap (k : Nat) :
    field x a (39*k+8) (site k)=(Cord.tap (base x a k) (a k)).1 := by
  rw [view _ _ _ _ (by decide),show site k+18*↑k= -1 by unfold site;omega]
  rfl

theorem through (k t : Nat) (l : t<39) (i : Int) :
    step (field x a (39*k+t)) i=run (rack x a k) (t+1) (i+18*↑k) := by
  rw [run,step,step,view _ _ _ _ l,view _ _ _ _ l,view _ _ _ _ l,
    show i-1+18*↑k=i+18*↑k-1 by omega,show i+1+18*↑k=i+18*↑k+1 by omega]

theorem ordinary (t : Nat) (i : Int)
    (h : (t+1)%39≠0 ∨ i≠site ((t+1)/39)) :
    field x a (t+1) i=step (field x a t) i := by
  let k := t/39
  have d : t=39*k+t%39 := by unfold k;omega
  have v := through x a k (t%39) (by omega) i
  rw [←d] at v
  rw [v]
  by_cases u : t%39+1<39
  · rw [show t+1=39*k+(t%39+1) by omega,view _ _ _ _ u]
  have e : t+1=39*(k+1) := by omega
  have z : i+18*↑(k+1)≠ -1 := by
    unfold site at h;omega
  rw [e,←Nat.add_zero (39*(k+1)),view _ _ _ _ (by decide),run,rack,
    Cord.replace _ _ _ z,base,Cord.step,Cord.second,Cord.first,←run_add,
    show i+18*↑(k+1)-18=i+18*↑k by omega,show t%39+1=39 by omega]
  rfl

end Rule30.Penta.Slant.Difference.Input.Lab
