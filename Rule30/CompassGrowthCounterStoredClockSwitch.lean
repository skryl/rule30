import Rule30.CompassGrowthCounterStoredClockEdit

/-!
One physical edit on an entire observed trajectory. Both the orbit
and the external clock start in exactly the ordinary way. At one
chosen instruction replace the output bit at its physical position,
then allow ordinary dynamics and the same online observer forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
open Ruler (frame)

def Edited (s : Nat → Crop) (x : Row) (t : Nat) (j : Int) (b : Bool) :=
  (∀ i<t, Covers (s i) (run x i)) ∧
    Stream (after s t) (replace (run x t) j b)

theorem same_before {s q : Nat → Crop} {t : Nat} (h : ∀ j<t, s j=q j) :
    (∀ j≤t, remaining s 1 j=remaining q 1 j) ∧
    (∀ j<t, fire s 1 j=fire q 1 j) := by
  have e (j : Nat) (l : j≤t) : remaining s 1 j=remaining q 1 j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [remaining,ih (by omega),h _ (by omega)]
      rfl
  exact ⟨e,fun j l => by rw [fire,e _ (by omega),h _ l];rfl⟩

theorem edit_site {x : Row} {t : Nat} {v : Window} (h : v.data=frame x t) (b : Bool) :
    replace (run x t) (port v+↑t) b=shift (write v b).data t := by
  funext i
  change replace (run x t) _ _ _=replace v.data (port v) b (i-↑t)
  rw [replace,replace,h,frame,Int.sub_add_cancel]
  split <;> split <;> first | rfl | omega

variable {k : Nat} {p : Program k} {c : State k} {s : Nat → Crop}

def tickAt (w : Pulse.Word) (n : Nat) := elapsed (start w) n+1

def Interrupt (s : Nat → Crop) (w : Pulse.Word) (n : Nat) (b : Bool) :=
  let t := tickAt w n
  Edited s (code.row w) t (port (visit w n)+↑t) b

theorem before (p : Program k) (c : State k) (n : Nat) (b : Bool)
    (a : Interrupt s (input p c) n b) :
    let t := tickAt (input p c) n
    remaining s 1 t=0 ∧ ∀ i<t,
      fire s 1 i=true ↔ ∃ m, i=tickAt (input p c) m ∧ Two.stopped p (source p c m) := by
  let w := input p c
  let t := tickAt w n
  let z := sample (start w)
  let q := fun j => if j<t then s j else z j
  have g : Stream q (code.row w) := by
    intro j
    dsimp only [q]
    split
    · rename_i h;exact a.1 j h
    exact loaded p c j
  obtain ⟨e,f⟩ := same_before (t:=t) (s:=s) (q:=q) fun j l => by simp [q,l]
  refine ⟨?_,?_⟩
  · have o := g
    unfold w at o
    rw [prepare] at o
    rw [show remaining s 1 _=_ from e t (Nat.le_refl _)]
    apply (due (installed p c) o.motion (upper p c) (g:=0) (Ruler.origin _).symm t).mpr
    exact ⟨n,by unfold t tickAt w;rw [started,date,Nat.zero_add]⟩
  intro i l
  rw [f _ l]
  exact Clock.exact p c g i

theorem switch (p : Program k) (c : State k) (n : Nat) (b : Bool)
    (a : Interrupt s (input p c) n b) (m : Nat) :
    let w := input p c
    let v := write (visit w n) b
    let d := source p c n
    fire s 1 (tickAt w n+m)=true ↔
      (m=0 ∧ Two.stopped p d ∧ b=true) ∨
      ∃ j, m=date (jump v) (move v) j ∧
        Two.stopped p (source p (update p d b) j) := by
  let w := input p c
  let v := visit w n
  let u := state (start w) n
  let t := tickAt w n
  have g : Live p (source p c n) u := by
    unfold u w
    rw [started]
    exact ((installed p c).trajectory n).1
  have f : Top u.data := by
    unfold u w
    rw [started,((installed p c).trajectory n).2.1]
    exact (upper p c).after _
  have x : v.data=frame (code.row w) t := (loop p c n).1
  have h : Stream (after s t) (replace (run (code.row w) t) (port v+↑t) b) := a.2
  rw [edit_site x b] at h
  dsimp only
  rw [tail (before p c n b a).1]
  exact continuation g f b h.shifted m

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
