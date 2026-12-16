import Rule30.CopperGuardDispatch

/-!
The finite table is sampled from the installed orbit at a packet
launch. The special displacement 2486 is exactly the marked route.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open Plan (Target)
open Queue (body)
open Queue.Echo (Trace Launch)
open Seal (state)
open Siren (active)

def width (p : Target) := (Queue.data (target p).prog).length

variable {p : Target} {L : Trace} {s r j i : Nat} {w v : Word} {b : Bool}

theorem index (p : Target) (i : Nat) :
    Queue.phase (target p).prog (3*(4*(Bell.phase p i).val+3))=
      Bell.phase (target p) (4*i+3) := by
  apply Fin.ext
  have h := rotated p i 3 (by decide)
  rw [h]
  have l := (Bell.phase (target p) (4*i+3)).isLt
  change _%(target p).prog.size=_
  rw [Nat.mul_div_cancel_left _ (by decide : 0<3),Nat.mod_eq_of_lt (by omega)]

theorem header (h : Launch (target p).prog L s j v) (i : Nat) (b : Bool) :
    payload p.prog.size (width p) L s (Bell.phase p i).val b=
      body (render (active p i b)) := by
  rw [←data]
  cases b with
  | false => rfl
  | true =>
    rw [payload,if_pos rfl,h.here,Queue.read,Queue.install,Queue.Panel.deck,Queue.panel,
      width,Queue.retained]
    change 2*Queue.fetch (target p).prog.size (Queue.data (target p).prog) _=_
    rw [Queue.retrieved,index]
    exact Queue.twice _

theorem reserved (u : Word) : body (encode u)≠2486 := by
  cases u
  · decide
  rw [first,body]
  simp [Bool.toNat];omega

theorem alarm (h : Launch (target p).prog L s j v) (i : Nat) (w : Word) (b : Bool) :
    payload p.prog.size (width p) L s (Bell.phase p i).val b=2486 ↔
      p.marked (state p i (b::w)) := by
  rw [header h]
  by_cases f : p.marked (state p i (b::w))
  · rw [Siren.signal f]
    exact iff_of_true (by decide) f
  rw [Siren.safe f]
  exact iff_of_false (reserved _) f

theorem receipt (h : Launch (target p).prog L s j (encode (b::w)))
    (g : Near s r j) (i : Nat) :
    ∃ t u, Dispatch p.prog.size (width p) L s r (Bell.phase p i).val b t u ∧
      Near t u (j+12) ∧
      Launch (target p).prog L t (j+12) (encode w++render (active p i b)) := by
  have f : render (active p i b)=flag ∨ ∃ v, render (active p i b)=encode v := by
    by_cases m : p.marked (state p i (b::w))
    · rw [Siren.signal m];exact .inl rfl
    rw [Siren.safe m];exact .inr ⟨_,rfl⟩
  have a := nextLaunch h
  obtain ⟨t,u,x,y,z⟩ := commit a.1 a.2 _ f
  refine ⟨t,u,⟨_,_,packetRead h g,?_⟩,y,z⟩
  rw [header h]
  exact x

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
