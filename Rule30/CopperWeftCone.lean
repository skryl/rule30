import Rule30.ForwardLoomSwitchBlock

/-! Two parts of a command tape can be assembled by a cut if the two reference rows overlap through both forward cones. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

def Above (x y : Row) (k : Int) := ∀ i≥k,x i=y i
def Below (x y : Row) (k : Int) := ∀ i<k,x i=y i

variable {x y : Row} {k m : Int} {t : Nat}

theorem Above.go (h : Above x y k) (t : Nat) : Above (run x t) (run y t) (k+↑t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    intro i l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Below.go (h : Below x y k) (t : Nat) : Below (run x t) (run y t) (k-↑t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    intro i l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Above.prior (h : Above x y k) (p : Above (step x) (step y) m) :
    Above x y (m-1) := by
  have g (n : Nat) : Above x y (max (k-↑n) (m-1)) := by
    induction n with
    | zero => exact fun i e => h _ (by omega)
    | succ n ih =>
      intro i e
      have q := p (i+1) (by omega)
      rw [step,step,show i+1-1=i by omega,ih (i+1) (by omega),ih (i+1+1) (by omega)] at q
      exact (show ∀a b c d : Bool,localRule a b c=localRule d b c → a=d from by decide) _ _ _ _ q
  exact fun i e => g (k-m+1).toNat i (by omega)

theorem Above.back (h : Above x y k) (p : Above (run x t) (run y t) m) :
    Above x y (m-↑t) := by
  induction t generalizing m with
  | zero => simpa using p
  | succ t ih =>
    rw [show m-↑(t+1:Nat)=m-1-↑t by omega]
    exact ih ((h.go t).prior p)

theorem Above.recover (h : Above x y k) (p : run x t=run y t) : x=y := by
  funext i
  have g : Above (run x t) (run y t) (i+↑t) := by rw [p];exact fun _ _ => rfl
  exact h.back g _ (by omega)

/-- Both forward cones see only the intended component. -/
theorem combine {z : Row} (xy : Above x y k) (yz : ∀i≥k,i<m → y i=z i)
    (gap : k+2*↑t≤m)
    (final : Below (run x t) (run z t) (k+↑t)) : x=fuse k z y := by
  have east : Above x (fuse k z y) k := fun i h => by rw [fuse,if_neg (by omega),xy _ h]
  have west : Below (fuse k z y) z m := by
    intro i h
    rw [fuse]
    split
    · rfl
    exact yz i (by omega) h
  apply east.recover (t:=t)
  funext i
  by_cases g : k+↑t≤i
  · exact east.go _ i g
  exact (final i (by omega)).trans (west.go _ i (by omega)).symm

end Rule30.Copper.Weft
