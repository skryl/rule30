import Rule30.CouplerStripeSelectBankRelayProgram

/-! The sending tap holds a copy of its earlier selected write,
up to a common additive correction. All four translated stretches
also share the entire lower history and the earlier 01 marker. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank

variable {x : Row} {s i j p h u w v d : Nat} {q r z m a : Bool}

theorem align (g : Source x s i p) (l : s+p≤w)
    (f : Rail.tracking x s i v a) : mode x i (w+v)=mode x i w := by
  obtain ⟨b,c,r,j⟩ := high g
  have e (u : Nat) (l : s≤u) : feed x (u+v) i=feed x u i :=
    (f u l).1 _ (by omega)
  have z : b+1≤w := by omega
  clear l
  induction z with
  | refl =>
    rw [show b+1+v=b+v+1 by omega,modeStep g (by omega),modeStep g (by omega),e _ c,j]
    simp
  | step d ih =>
    rename_i t
    have et : b+1≤t := d
    rw [show t+1+v=t+v+1 by omega,modeStep g (by omega),modeStep g (by omega),
      e _ (by omega),ih]

def Sent (x : Row) (i w : Nat) (q : Bool) :=
  Visit x i (w+1) q true ∧ Command (ray x (w+3)) (↑i+4) q ∧
    ray x (w+3) (↑i+3)=q ∧ ray x (w+4) (↑i+5)=(!q)

theorem sent (g : Source x s i p) (l : s+p≤w) (e : mode x i w=true)
    (f : Rail.tracking x s i v a) :
    Sent x i (w+v) (Trio.bit x i (w+1) ^^ a) := by
  have u := marker.mp ((align g l f).trans e)
  have b : address x i (w+v+1)=(Trio.bit x i (w+1) ^^ a) := by
    rw [show w+v+1=w+1+v by omega]
    exact (f _ (by omega)).2
  have c := attempt g (by omega) _ true ⟨b,u⟩
  exact ⟨c,issue c⟩

def drift (x : Row) (i w u : Nat) := Trio.bit x i (w+1) ^^ Trio.bit x i u

def Link (x : Row) (s i j p h w u d : Nat) (z m : Bool) :=
  ∀q r : Bool, ∃v : Nat,Rail.choices p h v ∧
    ∀k : Nat,
      let y := v+(h+h)*k
      Rail.tracking x s i y (Trio.bit x i (w+1) ^^ q) ∧ Sent x i (w+y) q ∧
        Write x i j (u+y) d (q ^^ drift x i w u) r z m

theorem link (g : Source x s i p) (l : s+p≤w) (e : mode x i w=true)
    (f : Program x s i j p h u d z m) : Link x s i j p h w u d z m := by
  intro q r
  obtain ⟨v,b,t⟩ := f (q ^^ drift x i w u) r
  refine ⟨v,b,fun k => ?_⟩
  obtain ⟨c,d⟩ := t k
  have y : (Trio.bit x i u ^^ (q ^^ drift x i w u))=(Trio.bit x i (w+1) ^^ q) := by
    unfold drift
    exact (show ∀a b q : Bool,(b ^^ (q ^^ (a ^^ b)))=(a ^^ q) by decide) _ _ _
  rw [y] at c
  have h := sent g l e c
  rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at h
  exact ⟨c,h,d⟩

end Rule30.WriteChain.Select.Bank.Relay
