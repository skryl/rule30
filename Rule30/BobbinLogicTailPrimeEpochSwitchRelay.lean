import Rule30.BobbinLogicTailPrimeEpochSwitchArithmetic

/-!
Choose a phase where the next site responds to the current high
parity. Work back to the last arithmetic change of that parity.
Between the two visits the same literal value is held. The entire
schedule survives every variation of the high operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
open Arithmetic (Agree)
open Ruler.Tapped.Flow (Digital)
open Transit

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {m : Nat} {f : Signals}

private theorem sensitive {u : Controlled.Test} {w : Arithmetic.Tape}
    (a : Controlled.Small (m+1) u) (h : Controlled.Exact.delta m u w=true) :
    ∃sign,∀v,Agree m v w → u v=(v m ^^ sign) := by
  refine ⟨w m ^^ u w,fun v e => ?_⟩
  by_cases q : v m=w m
  · have b : Agree (m+1) v w := by
      intro j l
      by_cases z : j=m
      · rwa [z]
      exact e j (by omega)
    rw [a _ _ b,q,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have r := (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ q
  have b : Agree (m+1) v (Integrals.flip w m) := by
    intro j l
    by_cases z : j=m
    · simp [z,Integrals.flip,r]
    simp [Integrals.flip,z,e j (by omega)]
  rw [a _ _ b,r]
  exact (show ∀x y z : Bool,(x ^^ y)=true → y=((!z) ^^ (z ^^ x)) by decide) _ _ _ h

private theorem enabled (p : Digital f) (m : Nat) :
    ∃k<2^m,∃sign,∀t,Agree m (f t) (f k) →
      (f t (m+1) ^^ f (t+1) (m+1))=(f t m ^^ sign) := by
  obtain ⟨w,h⟩ := Lag.essential (Lag.lookup.odd p p (m+1)) (Nat.lt_succ_self m)
  obtain ⟨sign,e⟩ := sensitive (Lag.lookup.low _ _ _) h
  obtain ⟨k,l,c⟩ := Lag.assign p m w
  have z := c 0
  rw [Nat.mul_zero,Nat.add_zero] at z
  refine ⟨k,l,sign,fun t a => ?_⟩
  have q := e (f t) (fun j b => (a j b).trans (z j b))
  rw [Lag.lookup.toggles p p] at q
  exact q

private theorem last (v : Nat → Bool) (a b : Nat) (l : a<b) (e : v a≠v b) :
    ∃k,a≤k ∧ k<b ∧ v k≠v (k+1) ∧ ∀j,k<j → j≤b → v j=v b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases z : v b=v (b+1)
    · have t : v a≠v b := fun q => e (q.trans z)
      have w : a≠b := fun q => t (congrArg v q)
      obtain ⟨k,c,d,f,g⟩ := ih (by omega) t
      refine ⟨k,c,by omega,f,fun j u y => ?_⟩
      by_cases x : j=b+1
      · rw [x]
      exact (g j u (by omega)).trans z
    exact ⟨b,by omega,by omega,z,fun j u y => congrArg v (by omega)⟩

private theorem linked (p : Digital f) (m s y t : Nat) :
    Agree m (f (setting f m (phase m s) y+t)) (f (s+t)) := by
  intro j l
  have e := p.stable l (phase m s+t) (s/2^m)
  rw [Nat.add_right_comm,phase,Nat.mod_add_div] at e
  exact (isolated p m (phase m s) y t _ l).trans e.symm

private theorem same_change (p : Digital f) (m s y t : Nat) :
    let n := setting f m (phase m s) y
    (f (n+t) m ^^ f (n+(t+1)) m)=(f (s+t) m ^^ f (s+(t+1)) m) := by
  have e := Lag.lookup.low f f m _ _ (linked p m s y t)
  rw [Lag.lookup.toggles p p,Lag.lookup.toggles p p,Capture.Relation.delta,
    Capture.Relation.delta,Nat.add_assoc,Nat.add_assoc] at e
  exact e

def Forwarded (trace : Signals) (m wait : Nat) (sign : Bool) :=
  trace 0 m≠trace 1 m ∧
  (∀j,0<j → j≤wait → trace j m=trace 1 m) ∧
  (trace wait (m+1) ^^ trace (wait+1) (m+1))=(trace 1 m ^^ sign)

theorem relay (p : Digital f) (m : Nat) :
    ∃x<2^m,∃wait,0<wait ∧ wait≤2^m ∧ ∃sign,∀y,
      Forwarded (fun t => f (setting f m x y+t)) m wait sign := by
  obtain ⟨k,_,sign,gate⟩ := enabled p m
  have nz := Nat.two_pow_pos m
  have a : f k m≠f (k+2^m) m := by rw [p m k];simp
  obtain ⟨s,lo,hi,c,r⟩ := last (fun j => f j m) k (k+2^m) (by omega) a
  let wait := k+2^m-s
  have w : s+wait=k+2^m := by unfold wait;omega
  refine ⟨phase m s,below m s,wait,by omega,by omega,sign,fun y => ?_⟩
  let n := setting f m (phase m s) y
  have first : f n m≠f (n+1) m := by
    have e := same_change p m s y 0
    exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → c≠d → a≠b by decide) _ _ _ _ e c
  have held (j : Nat) (l : 0<j) (u : j≤wait) : f (n+j) m=f (n+1) m := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases z : j=0
      · rw [z]
      have e := same_change p m s y j
      dsimp only at e
      rw [r (s+j) (by omega) (by omega),r (s+(j+1)) (by omega) (by omega)] at e
      exact (show ∀a b c : Bool,(a ^^ b)=(c ^^ c) → b=a by decide) _ _ _ e |>.trans
        (ih (by omega) (by omega))
  have ready : Agree m (f (n+wait)) (f k) := by
    intro j l
    rw [linked p m s y wait j l,w]
    simpa only [Nat.mul_one] using p.stable l k 1
  refine ⟨first,held,?_⟩
  have g := gate _ ready
  rw [held wait (by omega) (by omega),Nat.add_assoc] at g
  exact g

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
