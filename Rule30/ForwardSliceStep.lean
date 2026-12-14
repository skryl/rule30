import Rule30.ForwardSlicePulse

/-!
At each command the first and second changes are guaranteed. The
next launch starts scanning strictly below both. These coordinates
are used only to verify the pass.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open CTS (Program Config initial next)
open ForwardQueue (goal)

def midway (r : Device) (f : Source) (c : Control) (i : Nat) : Stage :=
  .half c (f i (r.P*first c.elapsed c.head)) (f i (r.P*first (c.time c.head) c.head))

def report (p : Program) (f : Source) (c : Control) :=
  response f (device p) c (depth p (c.head+1)) (depth p (c.head+2))

variable {p : Program} {w : Word} {v : Config p} {f : Source} {c : Control} {a : Nat}

theorem genuine.initial (g : genuine p w f) (m : Option Nat)
    (h : a≤depth p (c.head+1)) (n : Nat) :
    check (device p) f m (.waiting c) a n=
      check (device p) f m (midway (device p) f c (depth p (c.head+1)))
        (depth p (c.head+1)+1) n := by
  have u : ∀ k, a≤k → k<depth p (c.head+1) →
      pulse (device p) f m k (.waiting c)=(.waiting c,false) := by
    intro k _ hi
    simp only [pulse,period,g.before _ _ _ hi,Bool.false_eq_true,if_false]
  rw [quiet n h u]
  by_cases e : depth p (c.head+1)≤n
  · rw [enter e,pulse,period,g.hit,if_pos rfl]
    simp only [midway,period,Bool.false_or]
  rw [late (by omega),late (by omega : n<depth p (c.head+1)+1)]

theorem genuine.outcome (g : genuine p w f) (m : Option Nat)
    (h : a≤depth p (c.head+1)) (n : Nat) :
    let z := report p f c
    let k := depth p (c.head+2)
    check (device p) f m (.waiting c) a n=true ↔
      k≤n ∧ (vote (device p) m z.1 z.2=true ∨
        check (device p) f m (resume (device p) z) (k+1) n=true) := by
  let i := depth p (c.head+1)
  let k := depth p (c.head+2)
  let s := midway (device p) f c i
  have b : i+1≤k := farther p (by omega)
  have u : ∀ l, i+1≤l → l<k → pulse (device p) f m l s=(s,false) := by
    intro l _ hi
    simp only [s,midway,pulse,period,g.before _ _ _ hi,Bool.false_eq_true,if_false]
  have v : pulse (device p) f m k s=complete (device p) m (report p f c) := by
    simp only [s,midway,pulse,period,k,g.hit,if_true]
    unfold report response fetch i
    rw [period]
  rw [g.initial m h,quiet n b u]
  by_cases e : k≤n
  · rw [enter e,v]
    unfold k at e
    simp only [k,complete,Bool.or_eq_true,e,true_and]
  rw [late (by omega)]
  unfold k at e
  simp [e]

theorem future (c : Control) (a b : Option Bool) :
    (c.resolve a b).1.head=c.head := by
  cases a <;> rfl

theorem follows (p : Program) (f : Source) (c : Control) (b : Bool) :
    depth p (c.head+2)+1 ≤ depth p (((report p f c).1.move (device p) b).head+1) := by
  have z : (report p f c).1.head=c.head := future ..
  rw [(Control.shift _ _ _ 0).2.1,z]
  exact farther p (by omega)

theorem Resolved.next {z : Control × Option Bool} (h : Resolved w v z) {b : Bool}
    (a : z.2=some b) :
    Tracks w (z.1.move (device p) b) (CTS.next v) :=
  h.tracked.advance (h.head.symm.trans a) h.left

end Rule30.ForwardSlice
