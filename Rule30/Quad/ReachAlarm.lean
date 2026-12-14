import Rule30.Quad.ReachReceiver

/-!
At the fixed monitoring site, the comparison with one source flip
and a list of suppressions reports the opposite answer. Every
suppression is strictly above site 1, and running the same list
without the flip leaves the ordinary truth unchanged. The entire
controlling half-line is ready to continue after the comparison.
-/
namespace Rule30.Quad.Reach.Test
open Station (Ready)
open Compact (processor AtRead)
open Remote (tick)

variable {x y : Row} {old : Bool} {s u t n m : Nat} {a b : Int}

def changed (x : Row) (s : Nat) (a : Int) (l : Program) :=
  trial x s (flip (run x s) a) l

structure Comparison (x : Row) (s : Nat) (a : Int) (n : Nat) (l : Program) : Prop where
  start : 5≤a
  timing : s+l.length=tick n
  baseline : trial x s (run x s) l=run x (tick n)
  left : ∀ j≤0, changed x s a l j=run x (tick n) j
  data : changed x s a l 1=(!run x (tick n) 1)
  detector : Compact.alarm.fires (changed x s a l) ↔ ¬ Compact.alarm.fires (run x (tick n))
  reset : Ready (run (changed x s a l) 237) processor (run x (tick n) 1)

private theorem resume (h : AtRead y) : Ready (run y 237) processor (!(y 1)) := by
  have a := Adapter.input (j:=1) h
  have p := processor.execute (v:=Compact.plan) (b:=y 1) a
  change Motion.Left (run (run y 10) 17) (-21) Compact.plan ∧
    ReturnMemory.Out (run (run y 10) 17) (-21) (!(y 1)) at p
  have z := p.2.advance (y:=Station.wire processor) (k:=21) p.1 (Station.head processor)
  rw [←run_add,←run_add] at z
  exact ⟨z.1,z.2⟩

theorem result (h : Ready x processor old) (hi : 5≤a) (d : Into x s a (tick n)) :
    ∃ l, Comparison x s a n l := by
  obtain ⟨y,⟨l,time,e⟩,v,f⟩ := d
  have p : AtRead (run x (tick n)) := by
    rw [tick,run_add]
    exact untouched (h.forever n)
  have ne : y 1=(!run x (tick n) 1) := by
    cases z : y 1 <;> cases k : run x (tick n) 1 <;> simp_all
  have same : changed x s a l=y := e
  refine ⟨l,hi,time,by rw [ordinary,time],?_,same ▸ ne,?_,?_⟩
  · intro j hj
    rw [same,show j=0-↑(-j).toNat by omega,v,p]
  · rw [same,Compact.fires,Compact.fires,and_iff_right v.marker,and_iff_right p.marker,ne]
    simp
  rw [same]
  have q := resume v
  rwa [ne,Bool.not_not] at q

theorem to_five (h : Ready x processor old) (s n : Nat) (late : s+cost (n+4)≤t) :
    ∃ u≥s, Path x u (5+↑n) t 5 := by
  induction n generalizing s with
  | zero => exact ⟨t,by omega,.start⟩
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega,cost] at late
    obtain ⟨v,hv,p⟩ := ih (s+(n+4)+278) (by omega)
    obtain ⟨u,hu,q⟩ := neighbor h s (n+4) hv
    rw [show (1:Int)+↑(n+4)=5+↑n by omega] at q
    rw [show (5:Int)+↑(n+1)=5+↑n+1 by omega]
    exact ⟨u,hu,q.thenPath p⟩

/-- The control test at every sufficiently late sample from any
specified high position, with a chosen lower bound on the launch time. -/
theorem from_site (h : Ready x processor old) (s m n : Nat)
    (late : s+cost (m+4)≤n*272+27) :
    ∃ u≥s, ∃ l, Comparison x u (5+↑m) n l := by
  obtain ⟨r,lo,_,d⟩ := receiver (h.forever n)
  have q : Into x (n*272+r) 5 (tick n) := Into.delay (u:=n*272) d
  obtain ⟨u,hu,p⟩ := to_five h s m (show s+cost (m+4)≤n*272+r by omega)
  exact ⟨u,hu,result h (by omega) (q.back (along p (by decide)))⟩

theorem straight_test (x : Row) (s t : Nat) (a : Int) (lo : 3≤a) (after : s≤t) :
    Goes x s (flip (run x s) a) t (flip (run x t) (a+↑t-↑s)) := by
  induction after with
  | refl =>
    rw [show a+↑s-↑s=a by omega]
    exact .here _ _ _
  | @step t h ih =>
    change s≤t at h
    rw [show a+↑(t+1)-↑s=a+↑t-↑s+1 by omega]
    exact ih.thenTest (right x t _ (by omega))

theorem outgoing (p : Outward x s a n t b) (hi : 3≤a) :
    a≤b ∧ Goes x s (flip (run x s) a) t (flip (run x t) b) := by
  induction p with
  | ray h => exact ⟨by omega,straight_test _ _ _ _ hi h⟩
  | @cross n t b u _ l h ih =>
    obtain ⟨e,z⟩ := ih
    have dwell := pass l.before l.duration (by omega) (by omega) l.active
    exact ⟨by omega,(z.thenTest dwell).thenTest (straight_test _ _ _ _ (by omega) h)⟩

end Rule30.Quad.Reach.Test
