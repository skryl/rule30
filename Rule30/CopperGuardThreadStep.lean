import Rule30.CopperGuardThread

/-!
Exact compiled transitions for the ordinary and protective blocks.
They hold with any remaining queue behind each block.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

open Siren (write)

def Writes (i : Nat) (w : Word) (z : Tape) :=
  ∀ u, Siren.after (packet tag i (plain w++u)) (4*w.length)=
    packet tag (i+w.length) (u++z)

theorem seq {i : Nat} {u v : Word} {x y : Tape}
    (h : Writes i u x) (g : Writes (i+u.length) v y) : Writes i (u++v) (x++y) := by
  intro w
  rw [plainJoin,List.append_assoc,List.length_append,Nat.mul_add,Siren.add _ (4*u.length),
    h,List.append_assoc,g,List.append_assoc,Nat.add_assoc]

theorem nil (i : Nat) : Writes i [] [] := by
  intro u
  rw [List.append_nil];rfl

theorem one (i : Nat) (b : Bool) : Writes i [b] (write tag i (some b)) :=
  fun u => Siren.cycle tag i u (some b)

theorem low (i : Nat) : Writes i [false] [] := one _ _

theorem write0 (i : Nat) (a : i%4=0) : Writes i [true] [none] := by
  have f : Bell.phase tag i=⟨0,by decide⟩ := Fin.ext a
  have h := one i true
  rw [write,Siren.active,f] at h;exact h

theorem write1 (i : Nat) (a : i%4=1) : Writes i [true] (plain A) := by
  have f : Bell.phase tag i=⟨1,by decide⟩ := Fin.ext a
  have h := one i true
  rw [write,Siren.active,f] at h;exact h

theorem write2 (i : Nat) (a : i%4=2) : Writes i [true] (plain B) := by
  have f : Bell.phase tag i=⟨2,by decide⟩ := Fin.ext a
  have h := one i true
  rw [write,Siren.active,f] at h;exact h

theorem write3 (i : Nat) (a : i%4=3) : Writes i [true] [] := by
  have f : Bell.phase tag i=⟨3,by decide⟩ := Fin.ext a
  have h := one i true
  rw [write,Siren.active,f] at h;exact h

theorem blank (i m : Nat) : Writes i (zeros m) [] := by
  induction m generalizing i with
  | zero => exact nil i
  | succ m ih => exact seq (low i) (ih (i+1))

theorem single (i : Nat) (a : i%4=0) : Writes i I (plain A) := by
  have f := seq (low i) (seq (write1 (i+1) (by omega)) (blank (i+2) 2))
  exact f

theorem variableBit (i : Nat) (a : i%4=0) (b : Bool) :
    Writes i (D b) (plain A++if b then [] else plain B) := by
  cases b
  · have f := seq (low i) (seq (write1 (i+1) (by omega))
      (seq (write2 (i+2) (by omega)) (write3 (i+3) (by omega))))
    exact f
  have f := seq (low i) (seq (write1 (i+1) (by omega))
    (seq (low (i+2)) (write3 (i+3) (by omega))))
  exact f

theorem rewrite (i : Nat) (a : i%4=1) : Writes i A (plain A) := by
  have f := seq (write1 i a) (blank (i+1) 3)
  exact f

theorem marker (i : Nat) (a : i%4=1) : Writes i B [none] := by
  have f := seq (blank i 3) (write0 (i+3) (by omega))
  exact f

theorem many (w : Word) (m i d : Nat) (g : w.length=4) (a : i%4=d)
    (h : ∀ k, k%4=d → Writes k w (plain A)) : Writes i (rep w m) (buffer m) := by
  induction m generalizing i with
  | zero => exact nil _
  | succ m ih =>
    have e := seq (h i a) (ih (i+w.length) (by omega))
    rw [show plain A++buffer m=buffer (m+1) from List.map_append.symm] at e
    exact e

theorem fill (i m : Nat) (a : i%4=0) : Writes i (rep I m) (buffer m) :=
  many I m i 0 rfl a single

theorem rotate (i m : Nat) (a : i%4=1) : Writes i (records m) (buffer m) :=
  many A m i 1 rfl a rewrite

theorem through (m i : Nat) (h : i%4=1) (u : Tape) :
    Siren.after (packet tag i (buffer m++u)) (16*m)=
      packet tag (i+4*m) (u++buffer m) := by
  have a := rotate i m h u
  rw [length,show 4*(4*m)=16*m by omega] at a
  exact a

end Rule30.Copper.GuardThread
