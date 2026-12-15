import Rule30.WatchHeadRelay

/-!
A designated instruction tests its bit during the first substep
of each four-step group. The next two substeps implement one
optional output letter, then the fourth completes the group.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target Slot)

abbrev Frame := Nat × Word

def step (p : Target) (x : Frame) : Frame :=
  match x.2 with
  | [] => x
  | b::w => (x.1+1,w++emit p x.1 b)

def run (p : Target) (x : Frame) := iterateSource (step p) x

def Matches (p : Target) (j : Nat) (v : Word) : Prop :=
  ∀ i,(a : i<v.length) → bit p (j+i)=v[i]

def written (n : Nat) (b : Bool) (v : List Slot) :=
  if b then encode n (Plan.erase v) else []

theorem add (p : Target) (x : Frame) (m n : Nat) :
    run p x (m+n)=run p (run p x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add];exact ih (step p x)

theorem next (p : Target) (j : Nat) (b : Bool) (w : Word) :
    step p (j,b::w)=(j+1,w++emit p j b) := rfl

theorem chunk (p : Target) (i : Nat) :
    Matches p (size p*i) (control p (phase p i)) := by
  intro j h
  exact element p i j (by rw [full] at h;exact h)

theorem split {p : Target} {j : Nat} {u v : Word} (h : Matches p j (u++v)) :
    Matches p j u ∧ Matches p (j+u.length) v := by
  constructor
  · intro i a
    rw [h i (by rw [List.length_append];omega),List.getElem_append_left a]
  intro i a
  rw [Nat.add_assoc,h _ (by rw [List.length_append];omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem firstFour {p : Target} {j : Nat} {m : Bool} {s : Slot}
    (h : Matches p j (piece m s)) :
    bit p (j+1)=decide (s=some false) ∧ bit p (j+2)=decide (s=some true) := by
  exact ⟨h 1 (by simp [piece]),h 2 (by simp [piece])⟩

theorem group {p : Target} {j : Nat} {m : Bool} {s : Slot}
    (h : Matches p j (piece m s)) (a : j%4=0) (b : Bool) (w : Word) :
    run p (j,b::b::b::b::w) 4=(j+4,w++written (size p) b [s]) := by
  have e : run p (j,b::b::b::b::w) 4=
      (j+4,w++emit p j b++emit p (j+1) b++emit p (j+2) b++emit p (j+3) b) := by
    simp only [show 4=3+1 by decide,show 3=2+1 by decide,show 2=1+1 by decide,
      run,iterateSource,next,List.cons_append]
  have r := firstFour h
  rw [e]
  simp only [emit,effect,a,show (j+1)%4=1 by omega,show (j+2)%4=2 by omega,
    show (j+3)%4=3 by omega,r.1,r.2]
  cases s with
  | none => cases b <;> simp [written,Plan.erase,encode]
  | some c => cases c <;> cases b <;> simp [written,Plan.erase,encode]

theorem record (p : Target) (j : Nat) (m b : Bool) (v : List Slot) (w : Word)
    (h : Matches p j (lines m v)) (a : j%4=0) :
    run p (j,token (4*v.length) b++w) (4*v.length)=
      (j+4*v.length,w++written (size p) b v) := by
  induction v generalizing j w with
  | nil => simp [run,token,written,Plan.erase,encode,iterateSource]
  | cons s v ih =>
    rw [show lines m (s::v)=piece m s++lines m v by simp [lines]] at h
    obtain ⟨g,l⟩ := split h
    change Matches p (j+4) (lines m v) at l
    have t : token (4*(s::v).length) b++w=b::b::b::b::(token (4*v.length) b++w) := by
      rw [List.length_cons,Nat.mul_succ]
      simp [token,List.replicate_succ]
    rw [t,List.length_cons,Nat.mul_succ,Nat.add_comm (4*v.length) 4,add,
      group g a,List.append_assoc,ih _ _ l (by omega)]
    have u : written (size p) b (s::v)=written (size p) b [s]++written (size p) b v := by
      cases b
      · rfl
      cases s <;> simp [written,Plan.erase,encode]
    rw [u,Nat.add_assoc,List.append_assoc]

end Rule30.HeadRelay
