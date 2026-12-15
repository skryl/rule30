import Rule30.CompassBellCrestTempoFieldCarryPingRead

/-! The four-sample test catches the start of every run of marked replies after padding. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Lilt (pulse)

variable {m : Menu} {x : Row} {r : Nat → Row} {a : Bool} {t i j k n : Nat}

theorem start (h : Choral.Loaded m 0 x) (p : x 0=false) (t : Nat) :
    test (run x) 1 t ↔ Echo.onset (run x) t := by
  have q := Echo.ordinary h
  rw [p] at q
  rw [Echo.starts q]
  constructor
  · intro z
    obtain ⟨k,l,rfl,a,b⟩ := sound h p z
    exact ⟨k,rfl,a,by rw [Echo.joint,b,Bool.and_false];decide,l⟩
  rintro ⟨k,rfl,a,b,l⟩
  apply one h p l a
  cases k with
  | zero => omega
  | succ j =>
    rw [Nat.add_sub_cancel] at b ⊢
    rw [Echo.joint,Bool.and_eq_true,Recur.state] at a
    rw [Echo.joint,Bool.and_eq_true] at b
    cases e : Recur.state m false j <;> cases f : m j <;>
      simp [e,f,Recur.result] at a b ⊢

theorem anyMenu (s : m 0=true) :
    (∃t,test (run (Choral.initial m false)) 1 t) ↔ ∃k,Echo.joint m k := by
  obtain ⟨h,p⟩ := Choral.activated m false
  simp only [start h p]
  exact Echo.anyMenu s (Echo.installed m false)

theorem general (w : Word) :
    (∃t,test (run (Choral.seed (true::w))) 1 t) ↔
      Halts CTS.next Chime.target.marked (Chime.start w) := by
  obtain ⟨h,p⟩ := Choral.loaded (true::w)
  simp only [start h p]
  exact Echo.general w

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
