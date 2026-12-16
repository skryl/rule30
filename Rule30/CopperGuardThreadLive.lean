import Rule30.CopperGuardThreadSource

/-!
Exact first mark on the positive branch and perpetual ordinary
rotation on its control. Neither compiled program exhausts.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

open Siren (Burst)

theorem rotation (i s : Nat) (h : i%4=1) :
    Siren.after (packet tag i (buffer (s+1))) 16=packet tag (i+4) (buffer (s+1)) := by
  have e : buffer (s+1)=plain A++buffer s := List.map_append
  have f := rewrite i h (buffer s)
  have g : buffer s++plain A=buffer (s+1) := buffers s 1
  rw [g] at f
  rw [e] at f ⊢
  exact f

theorem quietLoop (s j k : Nat) (h : j≤s) :
    current s j true (4*test s+16*k)=packet tag (test s+4*k) (buffer (s+1)) := by
  induction k with
  | zero => exact generated s j h true
  | succ k ih =>
    have a := (timing s j h).2.2.1
    rw [Nat.mul_succ 16,←Nat.add_assoc,shift,ih,rotation _ _ (by omega),
      Nat.mul_succ 4,Nat.add_assoc (test s)]

theorem quietHead (s j : Nat) (h : j≤s) :
    current s j true (rank s)=packet tag (meet s) (buffer (s+1)) := by
  have e := quietLoop s j (s+2) h
  rw [show 4*test s+16*(s+2)=rank s by unfold rank meet;omega,
    show test s+4*(s+2)=meet s by unfold meet;omega] at e
  exact e

theorem onset (s j t : Nat) (b : Bool) :
    Burst (current s j b t).tape ↔
      ∃ i, 4*i<t ∧ tag.marked (Siren.after (start s j b) i) :=
  (Siren.test _).symm.trans (Siren.onset ..)

theorem first (s j : Nat) (h : j≤s) :
    Siren.First tag (start s j false) (mark s) := by
  have a : ¬Burst (current s j false (4*mark s)).tape := by
    rw [atMark _ _ h];exact Siren.clear (true::records (s+1))
  have f (i : Nat) (l : i<mark s) : ¬tag.marked (Siren.after (start s j false) i) :=
    fun x => a ((onset ..).mpr ⟨i,by omega,x⟩)
  refine ⟨?_,f⟩
  have z : Burst (current s j false (4*(test s+4))).tape := by
    rw [markerStep _ _ h]
    exact (Siren.occurs _).mpr (by simp)
  obtain ⟨i,u,v⟩ := (onset ..).mp z
  have e : i=mark s := by
    by_cases l : i<mark s
    · exact False.elim (f _ l v)
    unfold mark at *;omega
  rwa [e] at v

theorem quiet (s j i : Nat) (h : j≤s) :
    ¬tag.marked (Siren.after (start s j true) i) := by
  intro x
  have a : Burst (current s j true (4*test s+16*(i+1))).tape :=
    (onset ..).mpr ⟨i,by omega,x⟩
  rw [quietLoop _ _ _ h] at a
  exact (Siren.clear _) a

theorem marked (s j : Nat) (h : j≤s) (b : Bool) :
    Halts CTS.next tag.marked (start s j b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(first s j h).1⟩ rfl
  exact iff_of_false (fun ⟨i,x⟩ => quiet _ _ i h x) (by decide)

private theorem frozen (s : CTS.Config program) (h : CTS.halted s) (i : Nat) :
    iterateSource CTS.next s i=s := by
  have e : CTS.next s=s := by
    cases s with
    | mk ph w =>
      change w=[] at h
      subst w;rfl
  induction i with
  | zero => rfl
  | succ i ih => rw [iterateSource,e,ih]

theorem livePair (s j : Nat) (h : j≤s) (b : Bool) (t : Nat) :
    live program (input s j b) t := by
  intro i _ a
  have stopped (k : Nat) (p : i≤k) : (current s j b k).tape=[] := by
    rw [show k=i+(k-i) by omega,shift,Siren.after,frozen (current s j b i) a]
    exact a
  cases b
  · let k := i+4*mark s+1
    have f := stopped k (by unfold k;omega)
    have g : Burst (current s j false k).tape :=
      (onset ..).mpr ⟨_,by unfold k;omega,(first s j h).1⟩
    rw [f] at g
    exact Siren.clear [] g
  have f := stopped (4*test s+16*i) (by omega)
  rw [quietLoop _ _ _ h] at f
  exact List.cons_ne_nil true _ f

end Rule30.Copper.GuardThread
