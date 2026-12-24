import Rule30.CouplerStripeForgeWest

/-! At the eastern contact with the periodic carrier, a finite
connector and a periodic continuation produce a single high pulse
or its one-tick successor. The continuation is cut off in the
physical patch. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def hood (c v : Bool) : Nat :=
  if c then 0xcc5 else if v then 0x314 else 0x514
def right (c v : Bool) : Row := fun j =>
  (if c then if v then (0x22:Nat) else 0x36 else 0x11).testBit (j%6).toNat
def pulse (c v : Bool) : Row := fun j =>
  if j< -12 then Duplex.carrier (j+if c then 2 else 0)
  else if j<0 then (hood c v).testBit (j+12).toNat
  else right c v j

private theorem quiet (c v : Bool) (j : Int) : run (right c v) 4 j=false := by
  have h : Six (right c v) := fun _ _ p => by rw [right,right,p]
  apply h.clear
  clear h
  revert c v
  decide +kernel

private theorem alone : ∀c v : Bool,∀j : Fin 21,
    run (pulse c v) 4 (↑j.val-16)=ray Counter.one v.toNat (↑j.val-16) :=
  by decide +kernel

theorem eastern (c v : Bool) (j : Int) :
    run (pulse c v) 4 j=ray Counter.one v.toNat j := by
  by_cases p : j< -16
  · let m : Int := if c then 2 else 0
    have g := Duplex.shifted (x:=pulse c v) (y:=Duplex.carrier) (d:=-m)
      (a:=j-4+m) (b:=j+4+m) (fun i _ h => by
        rw [pulse,if_pos (by omega),show -m+i+(if c then (2:Int) else 0)=i by
          change -m+i+m=i;omega]) 4 (j+m) (by omega) (by omega)
    rw [show -m+(j+m)=j by omega,carrier] at g
    rw [g,(Counter.root.after _).blank _ (by omega)]
  by_cases q : j≤4
  · let k : Fin 21 := ⟨(j+16).toNat,by omega⟩
    have g := alone c v k
    rw [show (↑k.val:Int)-16=j by dsimp [k];omega] at g
    exact g
  have g := Duplex.shifted (x:=pulse c v) (y:=right c v) (d:=0)
    (a:=j-4) (b:=j+4) (fun i l _ => by
      rw [Int.zero_add,pulse,if_neg (by omega),if_neg (by omega)]) 4 j
    (by omega) (by omega)
  rw [Int.zero_add,quiet] at g
  rw [g]
  cases v
  · change false=Counter.one (j-↑(0:Nat))
    simp [Counter.one];omega
  change false=ray Counter.one (0+1) j
  rw [Carrier.advance]
  have f (i : Int) (r : 0<i) : ray Counter.one 0 i=false := by
    simp [ray,run,Counter.one,show i≠0 by omega]
  rw [f _ (by omega),f _ (by omega),f _ (by omega)]
  rfl

end Rule30.WriteChain.Forge
