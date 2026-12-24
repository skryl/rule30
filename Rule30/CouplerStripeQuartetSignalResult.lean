import Rule30.CouplerStripeQuartetSignalLift
import Rule30.CouplerStripeQuartetSignalCert

/-! Changing a single original input pin affects the selected
memory operation at every generated rank. The two addresses may
depend on their trajectories. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Head.Train.Compare.Order.Bridge
open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed tap span dest deepRow recovered compared)

variable {x y : Row} {s t n m : Nat} {w z : Nat → Bool} {q r : Bool}

theorem distinguish (h : installed x s n w q) (g : installed y t n z r)
    (l : n≤m) (e : ¬Match x y s t n m w z q r) :
    Responds (stream x s m) (stream y t m) (ready x y s t m) (2*span m) :=
  lift checked ranked h g l e

theorem recover (h : installed x s n w q) (g : installed y t n z r)
    (l : n≤m) (u : Nat) (a : ready x y s t m≤u)
    (e : (∀i,u≤i → i<u+2*span m → stream x s m i=stream y t m i) ∨
        (∀i,u≤i → i<u+2*span m → delta (stream x s m) i=delta (stream y t m) i)) :
    Match x y s t n m w z q r :=
  identify checked ranked h g l u a e

def Separates (x y : Row) (s t m : Nat) :=
  let k : Int := ↑(dest x s m)
  let j : Int := ↑(dest y t m)
  ∀u,ready x y s t m≤u →
    ∃i,u≤i ∧ i<u+2*span m ∧ Split x y k j (s+i) (t+i) ∧
      (Retains x k (s+i+1) ↔ ¬Retains y j (t+i+1))

theorem every (h : installed x s n w q) (g : installed y t n z r)
    (l : n≤m) (e : ¬Same n w z q r) : Separates x y s t m :=
  fun u a => acts checked ranked h g l e u a

theorem onePin (d n : Nat) (w : Nat → Bool) :
    let s := (Deep.path Deep.origin d).time
    let a := deepRow d n w false
    let b := deepRow d n w true
    (∃j,a j≠b j ∧ ∀i : Int,i≠j → a i=b i) ∧
      ∀m,n≤m → Separates a b s s m := by
  obtain ⟨b,c⟩ := Strip.Head.Train.Compare.Order.Bridge.Bank.onePin d n w
  refine ⟨⟨_,?_,c⟩,fun m l => every (recovered d n w false) (recovered d n w true) l
    (fun e => Bool.false_ne_true e.1)⟩
  rw [b false,b true]
  decide

theorem decisions (a b d n : Nat) (w : Nat → Bool) (z : a<b) :
    let s := (route (Strip.Head.Train.Compare.Order.Bridge.Bank.clockPort a b) d).time
    let t := (route (Strip.Head.Train.Compare.Order.Bridge.Bank.clockPort b a) d).time
    let x := Strip.Head.Train.Compare.Order.Bridge.Bank.compare a b d n w
    let y := Strip.Head.Train.Compare.Order.Bridge.Bank.compare b a d n w
    ∀m,n≤m → Separates x y s t m := by
  have h := compared a b d n w
  have g := compared b a d n w
  rw [decide_eq_true (by omega)] at h
  rw [decide_eq_false (by omega)] at g
  exact fun m l => every h g l (fun e => Bool.false_ne_true e.1.symm)

end Rule30.WriteChain.Quartet.Signal
