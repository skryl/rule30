import Rule30.TrackSpoolDuoRun

/-! Common initial-frame interface. A local operation followed
by a broadcast puts the actual second signal on a fixed raw ray,
even though its value is not known when the row is prepared. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def frame (w : List α) := Track.mark true w ++ [Sym.last]
def terminal (z : Int) (n : Nat) := finish a (radius a c) (z-8) n-12
def signal (z : Int) (v : List (Sym α)) :=
  let s := time a c v.length 2
  run (board a c z v) s (terminal a c z v.length+↑s)

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {v : List (Sym α)} {w : List α}
include ne

theorem fixedSignal (z : Int) (g : Packed true w v) (e : Ready c w)
    (e' : Ready c (Track.step c w))
    (first : Track.kind c w=.localStep) (thenB : Track.kind c (Track.step c w)=.broadcast) :
    signal a c z v=(Track.step c w).any c.flag := by
  let m : Mode := ⟨.localStep,false⟩
  have h := returned (active a c z v 2) false true
  have k : Aligned c m.kind v := uniform g (fun x u => (e.2.1 x u).trans first)
  have p : m.broadcast=false := rfl
  have l := high a c m zero k
  rw [p] at l
  have n : nextFrame a c (mode c w v) v=nextFrame a c m v := by
    rw [mode,first];rfl
  have d := (fresh a c ne g e (by rw [first];decide)).1
  rw [n] at d
  have b := broadcast d (fun x u => (e'.2.1 x u).trans thenB) (e'.2.2.2 thenB)
  simp only [signal,time,show ¬(2:Nat)=1 by decide,↓reduceIte,Nat.add_zero]
  exact h.trans (l.trans b)

include a in
theorem readyNext (g : Packed true w v) (e : Ready c w)
    (l : Track.kind c w≠.halt) (safe : Weave.Counter.Safe c w) :
    Ready c (Track.step c w) :=
  safe 1 (fresh a c ne g e l).1.active

theorem startup (z : Int) (safe : Weave.Counter.Safe c w) (l : Track.kind c w≠.halt) :
    let P := a.program c
    let u := a.input c w
    let f := shown a c z (frame w)
    let k := cost P u
    let d := cost P (f 1)
    f 0=u ∧
    iterateSource CTS.next (Switch.source P u) k=Switch.source P (f 1) ∧
    iterateSource CTS.next (Switch.source P u) (k+d)=Switch.source P (f 2) := by
  have h : w≠[] := by intro t;subst w;exact l rfl
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil h
  have k := Track.initial h
  have e : Ready c (x::xs) := safe 0 h
  exact commands a c ne z k (by simp) e l (readyNext a c ne k e l safe)

theorem rawNext (g : Packed true w v) (e : Ready c w)
    (l : Track.kind c w≠.halt) :
    a.Represents c (Track.step c w) (Herald.written (a.program c) (a.raw c v)) := by
  obtain ⟨h,b⟩ := fresh a c ne g e l
  exact ⟨_,h,b.symm⟩

theorem secondState (z : Int) (safe : Weave.Counter.Safe c w)
    (l : Track.kind c w≠.halt) (j : Track.kind c (Track.step c w)≠.halt) :
    a.Represents c (Track.step c (Track.step c w)) (shown a c z (frame w) 2) := by
  have h : w≠[] := by intro t;subst w;exact l rfl
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil h
  have k := Track.initial h
  have e : Ready c (x::xs) := safe 0 h
  have e' := readyNext a c ne k e l safe
  simp only [frame,Track.mark,List.cons_append] at k ⊢
  rw [secondCommand a c ne z k (by simp) e l e',firstCommand a c ne z k (by simp) e]
  obtain ⟨_,g,d⟩ := rawNext a c ne k e l
  rw [d]
  exact rawNext a c ne g e' j

end Rule30.TrackSpool.Duo
