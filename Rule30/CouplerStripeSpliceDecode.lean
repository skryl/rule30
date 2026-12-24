import Rule30.CouplerStripeSpliceRecover

/-! For fixed optional padding, decode the receiver position,
both counts, the elapsed age and the entire original row. Readback
uses inverse computation outside Rule 30. Forward execution uses none. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def seek (v : Word) : Nat → Nat → Nat
  | j,0 => j
  | j,n+1 => if atBit v (12*j+16) then j else seek v (j+1) n

open Strip.Launch (copies block0 west0)

private theorem marker (m : Nat) (b : Bool) (v : Word) (j : Nat) (l : j≤m) :
    atBit (arm m b v) (12*j+16)=true ↔ j=m := by
  induction m generalizing j with
  | zero =>
    rw [show j=0 by omega]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ m ih =>
    rw [arm,Nat.mul_succ,copies,copies]
    cases j with
    | zero => exact ⟨fun g => by contradiction,fun g => by omega⟩
    | succ j =>
      rw [Nat.mul_succ,Nat.add_right_cancel_iff]
      exact ih j (by omega)

theorem blocks (m : Nat) (b : Bool) (v : Word) (j n : Nat) (l : j≤m) (r : m≤j+n) :
    seek (arm m b v) j n=m := by
  induction n generalizing j with
  | zero => rw [seek];omega
  | succ n ih =>
    rw [seek]
    split
    next h => exact (marker m b v j l).mp h
    next h =>
      have c := mt (marker m b v j l).mpr h
      exact ih (j+1) (by omega) (by omega)

def decode (w : Nat) (v : Word) (bound : Nat) : Option (Nat × Nat × Nat × Row) :=
  (Ignition.scan v bound).map fun pair =>
    let m := seek pair.2 0 pair.2.length
    let k := (pair.2.length-pin m-29-12*w)/12
    let a := source k m+↑(span k w)+1
    (k,m,pair.1,undo a (writeTime k) (seed pair.2))

theorem restore {x : Row} {k m w : Nat} {b : Bool}
    (h : Carries x k m w b) (e : Ended x (source k m+↑(span k w)+1)) (t bound : Nat) :
    decode w (evolve (arm m b (payload x k m w)) t) bound=
      if t≤bound then some (k,m,t,x) else none := by
  let v := payload x k m w
  have a : seek (arm m b v) 0 (arm m b v).length=m :=
    blocks m b v 0 _ (by omega) (by rw [size,position];omega)
  have c : ((arm m b v).length-pin m-29-12*w)/12=k := by
    rw [size,show v.length=span k w from h.length]
    unfold span writeTime date;omega
  change decode w (evolve (arm m b v) t) bound=_
  rw [decode,scan (stamped _ _ _)]
  split
  · dsimp only [Option.map]
    rw [a,c,show seed (arm m b v)=run x (writeTime k) from h.launch.symm,restored e]
  rfl

end Rule30.WriteChain.Splice
