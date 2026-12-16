import Rule30.TrackFrontPeriod

namespace Rule30.TrackFront.Period
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot)
open Coupler.Wicket.Compact (Loop)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 450000

/-! A pair of equal column records inside a returning half-row
forces the two western half-rows to match all the way back. -/

structure Cycle (r : Nat → Row) (b : Int) (p : Nat) : Prop where
  positive : 0<p
  rule : ∀t<p,∀i<b,step (r t) i=r (t+1) i
  close : ∀i<b,r p i=r 0 i

def Match (r : Nat → Row) (p : Nat) (i j : Int) :=
  ∀t<p,r t i=r t j

variable {r : Nat → Row} {b i j : Int} {p : Nat}

theorem legal (h : Cycle r b p) (l : i+1<b) : Legal (trace r i) p := by
  constructor
  · intro t _
    exact (show ∀u v,letter u v≤2 by decide) _ _
  intro t z e
  rw [trace,←h.rule _ (by omega) _ (by omega),←h.rule _ (by omega) _ l,
    step,step,Int.add_sub_cancel]
  exact (show ∀a u v w,letter u v=1 →
      letter (localRule a u v) (localRule u v w)≠2 by decide) _ _ _ _ e

theorem Match.stepEqual (h : Cycle r b p) (l : i<b) (u : j<b)
    (m : Match r p i j) (t : Nat) (d : t<p) :
    step (r t) i=step (r t) j := by
  rw [h.rule t d i l,h.rule t d j u]
  by_cases k : t+1=p
  · rw [k,h.close _ l,h.close _ u];exact m 0 h.positive
  exact m _ (by omega)

theorem shift (h : Cycle r b p) (l : i<b) (u : j<b)
    (m : Match r p i j)
    (v : ∀t<p,(r t i || r t (i+1))=(r t j || r t (j+1))) :
    Match r p (i-1) (j-1) := by
  intro t d
  have y := m.stepEqual h l u t d
  rw [step,step,localRule,localRule,v t d] at y
  exact (show ∀a b c : Bool,(a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ y

theorem back (h : Cycle r b p) (l : i<b) (u : j<b)
    (m : Match r p i j) (n : Match r p (i-1) (j-1)) (k : Nat) :
    Match r p (i-↑k) (j-↑k) := by
  induction k generalizing i j with
  | zero => simpa using m
  | succ k ih =>
    have s := shift h (i:=i-1) (j:=j-1) (by omega) (by omega) n (by
      intro t d
      rw [Int.sub_add_cancel,Int.sub_add_cancel,m t d,n t d])
    rw [show i-↑(k+1:Nat)=i-1-↑k by omega,show j-↑(k+1:Nat)=j-1-↑k by omega]
    exact ih (by omega) (by omega) n s

theorem equal (h : Cycle r b p) (l : i+1<b) (u : j+1<b)
    (e : serial p (trace r i)=serial p (trace r j)) :
    ∀k,k≤j → r 0 (k+(i-j))=r 0 k := by
  have d := unique (legal h l) (legal h u) e
  have f (t : Nat) (v : t<p) : r t i=r t j ∧
      (r t i || r t (i+1))=(r t j || r t (j+1)) :=
    (show ∀a b c d,letter a b=letter c d → a=c ∧ (a || b)=(c || d)
      by decide) _ _ _ _ (d _ v)
  have m : Match r p i j := fun t v => (f t v).1
  have n := shift h (by omega : i<b) (by omega : j<b) m (fun t v => (f t v).2)
  intro k y
  have z := back h (by omega : i<b) (by omega : j<b) m n (j-k).toNat 0 h.positive
  rwa [show i-↑(j-k).toNat=k+(i-j) by omega,show j-↑(j-k).toNat=k by omega] at z

end Rule30.TrackFront.Period
