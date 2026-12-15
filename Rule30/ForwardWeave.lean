import Rule30.ForwardWeaveRelease

/-!
A cyclic tag stream on physical westbound pulses of an ordinary Queue row.
Only the auxiliary live END flag and one actual cell enter the continuous
alarm. Relay memory and trit transmission remain auxiliary. This is not
a pattern criterion for Rule 30 by itself.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)


/-- At time t, site a, the incoming trit of a live pulse. Messages are
released and routed by the physical tests in ForwardWave. -/
def label (p : Program) (w : Word) (t : Nat) (a : Int) (x : Digit) :=
  ∃ l, ∃ r : Port p (pack w), Boot l r ∧ Carries l r t a x

def fires (p : Program) (w : Word) :=
  ∃ t a, label p w t a none ∧ run ((encoding p).row w) t a=false

theorem unique {p : Program} {w : Word} {t : Nat} {a : Int} {x y : Digit}
    (h : label p w t a x) (g : label p w t a y) : x=y := by
  obtain ⟨_,_,f,u⟩ := h
  obtain ⟨_,_,e,v⟩ := g
  obtain ⟨rfl,rfl⟩ := f.unique e
  exact coordinate f.ready.start u v

/-- On every nonempty input both indications occur separately, even when
the source never halts. The coincidence is essential. -/
theorem separate (p : Program) (w : Word) (a : w≠[]) :
    (∃ t i, label p w t i none ∧ run ((encoding p).row w) t i=true) ∧
    (∃ t i b, label p w t i (some b) ∧ run ((encoding p).row w) t i=false) := by
  obtain ⟨l,r,h,g⟩ := boot p w
  let n := width w-1
  let i := station p r.post.rank
  have z : r.input n=none := by
    rw [g.start.tape]
    change stream w n=none
    rw [blank,show n+1=width w from Nat.sub_add_cancel (positive w)]
    exact Nat.dvd_refl _
  have u : r.post.hit n=false := by
    by_cases v : r.post.hit n=true
    · exact False.elim (a (stop g.start v z))
    simp [v]
  have l0 (m : Nat) : label p w (date p (r.post.time m) i) (site p (r.post.time m) i)
      (r.input m) :=
    ⟨l,r,h,_,i,.wire g.west (Nat.le_refl _),rfl,rfl⟩
  have z0 (m : Nat) :
      run ((encoding p).row w) (date p (r.post.time m) i) (site p (r.post.time m) i)=
        (!r.post.hit m) :=
    written (reached (r.post.reached m) (ForwardWave.reaches p _) (Nat.le_refl _))
  constructor
  · exact ⟨_,_,z ▸ l0 n,(z0 n).trans (by rw [u];rfl)⟩
  obtain ⟨b,e⟩ : ∃ b, r.input 0=some b := by
    rw [g.start.opening]
    change ∃ b, w.head?=some b
    cases w with
    | nil => contradiction
    | cons b _ => exact ⟨b,rfl⟩
  exact ⟨_,_,b,e ▸ l0 0,(z0 0).trans (by rw [r.post.initial];rfl)⟩

theorem correct (p : Program) (w : Word) :
    Halts CTS.next halted (CTS.initial p w) ↔ fires p w := by
  constructor
  · intro u
    obtain ⟨l,r,f,g⟩ := boot p w
    obtain ⟨t,a,h,b⟩ := (alarm g.start g.bound g.west).mp u
    exact ⟨t,a,⟨l,r,f,h⟩,b⟩
  rintro ⟨t,a,⟨_,_,g,h⟩,b⟩
  exact (alarm g.ready.start g.ready.bound g.ready.west).mpr ⟨t,a,h,b⟩

end Rule30.ForwardWeave
