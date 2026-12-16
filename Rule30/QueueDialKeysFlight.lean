import Rule30.QueueDialKeysMount

/-! Delivery of a raw cascade bit. The diagnostic trajectory has
to protect the stationary observer on every tick, even while the
cascade runs. No constraints are needed east of the released bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
open Compass.Pulse (Word)
open QueueVeto
open CyclicScan
open Ruler (frame)

variable (q : Fold.Request)

open Tower.Sentry.Canal (atZero hit)

structure Output (x : Nat → Row) (z : Bool) : Prop where
  early : ∀ t<Fold.release q,∀ j<Fold.port q,x t j=clean q t j
  west : ∀ j<axis q,x (Fold.release q) j=clean q (Fold.release q) j
  blank : ∀ j≥axis q-2*↑(gap q),j<axis q → x (Fold.release q) j=false
  bit : x (Fold.release q) (axis q)=z
  later : ∀ t,x (Fold.release q+t)=run (x (Fold.release q)) t

def verdict (x : Nat → Row) (z : Bool) :=
  (z=true → ∀t, ¬Watched.alarm.fires (x t)) ∧
  (z=false → Watched.alarm.fires (x (Fold.report Frontier.fixed q)) ∧
    ∀t<Fold.report Frontier.fixed q, ¬Watched.alarm.fires (x t))

theorem leftward (x : Row) (d : Nat) (j : Int)
    (a : ∀i≥j-2*↑d,i<j → x i=false) :
    run x d (j-↑d)=x j := by
  induction d generalizing x j with
  | zero => simp [run]
  | succ d ih =>
    have g : ∀i≥j-1-2*↑d,i<j-1 → run x 1 i=false := by
      intro i l u
      rw [run,Rule30.step,run,a _ (by omega) (by omega),a _ (by omega) (by omega),
        a _ (by omega) (by omega)]
      rfl
    rw [show j-↑(d+1:Nat)=j-1-↑d by omega,Nat.add_comm d 1,run_add,ih _ _ g,
      run,Rule30.step,run,a _ (by omega) (by omega),a _ (by omega) (by omega),Int.sub_add_cancel]
    simp [localRule]

variable {q} (h : mounted q)
include h

theorem output {s : Nat} {i : Int} (e : effective q.w q.b s i) :
    Output q (trial q s i) (!Fold.result q) := by
  obtain ⟨a,b,c⟩ := launch h e
  refine ⟨?_,a,b,c,?_⟩
  · intro t l j g
    obtain ⟨_,_,u⟩ := timing h
    have := longer q
    unfold axis at u
    exact beyond h e _ (Nat.le_of_lt l) _ (by omega)
  intro t
  have := (timing h).1
  have : s≤wait q := e.1
  rw [trial,trial,if_neg (by omega),if_neg (by omega),←run_add,
    show Fold.release q+t-(Fold.buildAt q+s)=Fold.release q-(Fold.buildAt q+s)+t by omega]

variable {x : Nat → Row} {z : Bool} (a : Output q x z)
include a

theorem Output.arrives : x (Fold.contact Frontier.fixed q) (Fold.port q)=z := by
  obtain ⟨_,d,l⟩ := timing h
  rw [←d,a.later,show Fold.port q=axis q-↑(gap q) by omega,leftward _ _ _ a.blank,a.bit]

theorem Output.protect (t : Nat) (l : t≤Fold.contact Frontier.fixed q) (i : Int) (g : i<Fold.port q) :
    x t i=clean q t i := by
  by_cases e : t<Fold.release q
  · exact a.early t e i g
  obtain ⟨_,d,k⟩ := timing h
  rw [show t=Fold.release q+(t-Fold.release q) by omega,a.later,clean,run_add]
  exact light_cone (fun j _ hi => a.west j (by omega))

theorem Output.quiet (t : Nat) (l : t<Fold.contact Frontier.fixed q) :
    ¬Watched.alarm.fires (x t) := by
  have c : ¬Watched.alarm.fires (clean q t) := by
    rw [clean,Fold.start,←run_add]
    exact Frontier.prior _ _ _ _ (by rw [←Fold.contactDate];omega)
  have p : (1:Int)<Fold.port q := by unfold Fold.port Frontier.origin;omega
  rw [atZero,hit] at c ⊢
  rwa [Output.protect h a t (by omega) 0 (by omega),Output.protect h a t (by omega) (0+1) (by omega)]

theorem Output.resume (t : Nat) :
    x (Fold.contact Frontier.fixed q+t)=run (x (Fold.contact Frontier.fixed q)) t := by
  rw [←(timing h).2.1,Nat.add_assoc,a.later,a.later,run_add]

theorem Output.report : verdict q x z := by
  let c := Fold.contact Frontier.fixed q
  have r : Fold.report Frontier.fixed q=c+(72+129*Frontier.links q.w.length) := by
    have g := Fold.reportDate Frontier.fixed q
    rw [Frontier.report,←Fold.contactDate] at g
    unfold c;omega
  have m : Coupler.Panel (x c) (Frontier.hub q.w.length) := by
    apply (Frontier.panel Frontier.fixed q.w q.b).free
    intro i l
    rw [Output.protect h a c (Nat.le_refl _) _ l,clean,Fold.start,←run_add]
    rw [show Fold.delta q+c=(Frontier.fixed q.w q.b).tick from Fold.contactDate _ _]
    rfl
  constructor
  · intro y t
    by_cases g : t<c
    · exact Output.quiet h a _ g
    rw [show t=c+(t-c) by omega,Output.resume h a]
    exact Frontier.silence m ((Output.arrives h a).trans y) _
  intro y
  have u := Frontier.ignition m ((Output.arrives h a).trans y)
  rw [r]
  constructor
  · rw [Output.resume h a];exact u.1
  intro t l
  by_cases g : t<c
  · exact Output.quiet h a _ g
  rw [show t=c+(t-c) by omega,Output.resume h a]
  exact u.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
