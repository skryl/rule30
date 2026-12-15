import Rule30.CompassTridentBeat

/-!
The shared timing walker uses the rear signals to time a write.
The front lane freezes its markers and keeps both cells on their rays.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

open ForwardBounce (Desk State coast)
open ForwardLocal (Steps Home now ride penalty)
open ForwardSlice (Device)
open ForwardTandem (item)
open Pulse (Word)

def Write (d : Nat) (a : Desk) (v : Bank) (bit : Bool) (x : Desk) (t : Nat) :=
  ∃ b w c z k y u, First d a v x b w ∧ Steps 16 0 (now d b-now d x) y ∧
    Step d b w c z k ∧ ride d 16 (penalty bit) b c y u ∧
    Home 16 (now d c) u (now d (coast d x t))

inductive Emit (d : Nat) (a : Desk) (v : Bank) : Word → Desk → Desk → Prop
  | done {x} : Emit d a v [] x x
  | put {h w x t y} : Write d a v h x t →
      Emit d a v w (coast d x t) y → Emit d a v (h::w) x y

def Command (d : Nat) (a : Desk) (v : Bank) (table : Device) (x : State) (u : Bank)
    (y : State) (z : Bank) :=
  ∃ bit b, Read d x.front u (some bit) b z ∧
    Emit d a v (item table x.slot bit) b y.front ∧ y.slot=(x.slot+1)%table.size

variable {d i : Nat} {a b c : Desk} {s t r : Trestle.Bank} {v w z : Bank}
  {p : Device} {bit : Bool} {l : Word} {x y : State}

theorem Sync.write (h : Sync s v) : Write d a v bit b i ↔ Trestle.Write d a s bit b i := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,f,j,q,k,m⟩
    obtain ⟨_,u,g⟩ := h.rise' f
    obtain ⟨_,p,_⟩ := g.step' q
    exact ⟨_,_,_,_,_,_,_,u,j,p,k,m⟩
  rintro ⟨_,_,_,_,_,_,_,f,j,q,k,m⟩
  obtain ⟨_,u,g⟩ := h.rise f
  obtain ⟨_,p,_⟩ := g.step q
  exact ⟨_,_,_,_,_,_,_,u,j,p,k,m⟩

theorem Sync.emit (h : Sync s v) : Emit d a v l b c ↔ Trestle.Emit d a s l b c := by
  constructor
  · intro f
    induction f with
    | done => exact .done
    | put k _ ih => exact .put (h.write.mp k) ih
  intro f
  induction f with
  | done => exact .done
  | put k _ ih => exact .put (h.write.mpr k) ih

theorem Sync.command (h : Sync s v) (g : Sync t w) (f : Trestle.Command d a s p x t y r) :
    ∃ z, Command d a v p x w y z ∧ Sync r z := by
  obtain ⟨_,_,q,k,m⟩ := f
  obtain ⟨_,u,l⟩ := g.read q
  exact ⟨_,⟨_,_,u,h.emit.mpr k,m⟩,l⟩

theorem Sync.command' (h : Sync s v) (g : Sync t w) (f : Command d a v p x w y z) :
    ∃ r, Trestle.Command d a s p x t y r ∧ Sync r z := by
  obtain ⟨_,_,q,k,m⟩ := f
  obtain ⟨_,u,l⟩ := g.read' q
  exact ⟨_,⟨_,_,u,h.emit.mp k,m⟩,l⟩

end Rule30.Rotor.Front.Pair.Compass.Trident
