import Rule30.TrackSpoolForecastMask
import Rule30.DoubleRelayBobbinUniversalDigits

/-!
The interpreter always exits through the same stop label with a
positive first counter and a zero second counter. Therefore its
compressed first control letter at halt is unique, even though the
remaining tape and the elapsed time depend on the computation.
-/
namespace Rule30.TrackSpool.Forecast
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

def finish (x : Nat) : Two.Config (Fin Universal.size) :=
  Two.Quotient.initial Universal.alphabet Universal.interpreter (.stop,x)

theorem done (x : Nat) : Two.stopped Universal.program (finish x) :=
  (Universal.status (.stop,x)).mpr rfl

theorem positiveExit {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))
    (h : Two.stopped p s) :
    ∃x n,0<x ∧ iterateSource (Two.step Universal.program) (Universal.initial p s) n=finish x := by
  obtain ⟨t,u⟩ := Universal.fetch p s
  unfold Two.stopped at h
  rw [h] at u
  have q := u.trans (Universal.decode _ _ _ (Universal.field 0 (Universal.field 0 t)) 0 (by decide))
  obtain ⟨n,_,g⟩ := Universal.compiled q
  exact ⟨_,n,Universal.positive _ _ _ _ _ _,g⟩

theorem terminal {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))
    (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃x n,0<x ∧ iterateSource (Two.step Universal.program) (Universal.initial p s) n=finish x := by
  obtain ⟨k,h⟩ := h
  induction k generalizing s with
  | zero => exact positiveExit p s h
  | succ k ih =>
    by_cases a : Two.stopped p s
    · exact positiveExit p s a
    obtain ⟨i,_,v⟩ := Universal.transition p s a
    obtain ⟨x,j,l,t⟩ := ih _ h
    exact ⟨x,i+j,l,by rw [Two.Quotient.compose,v,t]⟩

open Weave Counter

theorem reach {Q : Type} (p : Program Q) (s t : Two.Config Q)
    (k : Nat) (e : Fits s k) (n : Nat) (h : iterateSource (Two.step p) s n=t) :
    ∃m d,Fits t d ∧
      iterateSource (Track.step (controller p)) (encode s k) m=encode t d := by
  induction n generalizing s k with
  | zero => rw [iterateSource] at h;subst t;exact ⟨0,k,e,rfl⟩
  | succ n ih =>
    by_cases a : Two.stopped p s
    · rw [Two.fixed a] at h;subst t;exact ⟨0,k,e,rfl⟩
    obtain ⟨j,d,l,b⟩ := ih _ _ (nextFits p s k e) h
    exact ⟨duration p s k+j,d,l,by rw [Two.Quotient.compose,(instruction p s k e a).2,b]⟩

def finalLetter := Small.shrink (Counter.fresh (finish 0).pc false true true false)

theorem lastKind : (Small.machine Universal.program).kind finalLetter=.halt := by
  have q := done 0
  unfold Two.stopped at q
  change (if stopping Universal.program (finish 0).pc then Track.Kind.halt else .localStep)=_
  rw [stopping,q];rfl

theorem finishHead {x k : Nat} (h : 0<x) (e : Fits (finish x) k) :
    (encode (finish x) k)[0]?=some (Small.expand finalLetter) := by
  have j : (finish x).x<2^(k+1) := e.1
  have u : label k (finish x).x 0=false := by
    rw [label,decide_eq_false]
    intro f
    have v : x=0 := (Index.zero _ _ j).mp f.symm
    omega
  have v : label k (finish x).y 0=true := by
    change decide (0=Index.reverse (k+1) 0)=true
    rw [Index.nil,decide_eq_true rfl]
  rw [List.getElem?_eq_getElem (by rw [Counter.length];exact positive _),atCell,origin,u,v,
    decide_eq_false (Nat.ne_of_lt (Nat.two_pow_pos k))]
  rfl

end Rule30.TrackSpool.Forecast
