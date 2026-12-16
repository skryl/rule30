import Rule30.TagRelayApexTagSelect
import Rule30.TagRelayApexTagLatchCheck
import Rule30.TagRelayApexTagRun

/-! The same generated site on every third visit distinguishes 011
from the empty queue. Complementing it exchanges two closed orbits
of the register. This comparison never changes the western tape. -/
namespace Rule30.TagRelay.Apex.Tag.Latch
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Recurrent (toggle)

variable {x y : Row} {b : Bool} {m : Nat}

theorem source (b : Bool) :
    tape (input b)=(if b then [true] else []) ∧
    tape (label b)=(if b then bits "011" else []) := by
  decide +revert +kernel

theorem gate (g : Ready x (Print.finish.issue spins y) (input b)) :
    run x 16992 168=(!b) ∧
    Ready (run x 17380) y (label b) ∧
    Ready (run (toggle (run x 16992) 168) 388) y (label (!b)) := by
  have a := Select.bit (q:=3) g (by decide)
  have u := Print.finish.returned g
  have v := Select.forward (q:=3) (j:=Print.arrive (input (!b))) g received_edit
  have p : ∀c : Bool,phase (Print.arrive (input c)) spins=label c := by decide +kernel
  have q : ∀c : Bool,(message (input c)).testBit 3=(!c) := by decide +kernel
  rw [q] at a
  rw [p] at v
  change Ready _ _ (phase (Print.arrive (input b)) spins) at u
  rw [p] at u
  exact ⟨a,u,v⟩

theorem stable (b : Bool) : position (label b) 3=label b := by decide +revert +kernel

theorem cycles (g : Prepared x (label b)) (m : Nat) :
    Prepared (run x (52140*m)) (label b) :=
  Select.every g (stable b) m

def date (m : Nat) := 52140*m+51752
def next (m : Nat) := 52140*(m+1)
def edit (x : Row) (m : Nat) := toggle (run x (date m)) 168
def resume (x : Row) (m : Nat) := run (edit x m) 388

theorem single (x : Row) (m : Nat) (j : Int) :
    edit x m j≠run x (date m) j ↔ j=168 := Recurrent.toggle_one _ _ _

theorem duration (m : Nat) : date m+388=next m := by unfold date next;omega

theorem switch (g : Prepared x (label b)) (m : Nat) :
    run x (date m) 168=(!b) ∧ Prepared (resume x m) (label (!b)) := by
  have a := Select.entry (cycles g m)
  have p : ∀c : Bool,position (label c) 2=input c := by decide +kernel
  rw [p] at a
  have h := gate a
  rw [resume,edit,date,show 52140*m+51752=52140*m+34760+16992 by omega,
    run_add _ (52140*m+34760),run_add _ (52140*m)]
  exact ⟨h.1,h.2.2⟩

/-- The changed bit returns to its own site 52,140 ticks later and
then on every lap. The ordinary and edited traces remain opposite. -/
theorem persistent (g : Prepared x (label b)) (m n : Nat) :
    run x (next m+date n) 168=(!b) ∧ run (resume x m) (date n) 168=b := by
  rw [run_add]
  have a := switch (switch g m).2 n
  rw [Bool.not_not] at a
  exact ⟨(switch (cycles g (m+1)) n).1,a.1⟩

/-- A second isolated edit at the very same site restores the original
queue and every later western instruction. -/
theorem rearm (g : Prepared x (label b)) (m n : Nat) :
    Prepared (resume (resume x m) n) (label b) := by
  have a := (switch (switch g m).2 n).2
  rwa [Bool.not_not] at a

theorem empty_iff (b : Bool) (n : Nat) : reaches (label b) n=[] ↔ b=false := by
  have h (r : Nat) (l : r<3) : position (label b) r=5 ↔ b=false :=
    (by decide +kernel : ∀c : Bool,∀s : Fin 3,position (label c) s.val=5 ↔ c=false) b ⟨r,l⟩
  have u (k : Nat) : position (label b) (k+3)=position (label b) k := by
    induction k with
    | zero => exact stable b
    | succ k ih =>
      have e : move (k+3)=move k := by unfold move program;rw [same]
      rw [show k.succ+3=k+3+1 by omega,Tag.next _ (k+3),Tag.next _ k,ih,e]
  rw [←empty]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<3
    · exact h n l
    have v := u (n-3)
    rw [show n-3+3=n by omega] at v
    rw [v]
    exact ih _ (by omega)

theorem detector (g : Prepared x (label b)) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ b=false ∧ ∃n,t=17380*n+2109 := by
  rw [alarm g]
  simp only [empty_iff,visit]
  constructor
  · rintro ⟨n,a,r⟩; exact ⟨r,n,a⟩
  rintro ⟨r,n,a⟩; exact ⟨n,a,r⟩

theorem marked (g : Prepared x (label b)) (m n : Nat) :
    run x (next m+17380*n+2115) sensor=(!b) ∧
    run (resume x m) (17380*n+2115) sensor=b := by
  rw [Nat.add_assoc,run_add x (next m)]
  have h (z : Row) (c : Bool) (u : Prepared z (label c)) :
      run z (17380*n+2115) sensor=(!c) := by
    simpa [visit,empty_iff] using mark u n
  rw [next,h _ _ (cycles g (m+1)),h _ _ (switch g m).2,Bool.not_not]
  exact ⟨rfl,rfl⟩

end Rule30.TagRelay.Apex.Tag.Latch
