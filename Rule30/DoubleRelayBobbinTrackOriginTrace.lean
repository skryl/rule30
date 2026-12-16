import Rule30.DoubleRelayBobbinTrackOriginEdges

/-! A checksum from two fixed laboratory columns. The triangular inverse reconstructs elapsed time since release, without observing the release itself. All calculations are external and the recording length can grow. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

/-- A raw receiver seeing site zero plus the OR of sites zero and
one. On a high at zero the second cell is immaterial. -/
abbrev Stream := Nat → Bool × Bool

def record (x : Row) : Stream := fun t => (run x t 0,run x t 0 || run x t 1)

def back (f : Stream) : Nat → Nat → Bool
  | 0,t => (f t).1
  | 1,t => (f (t+1)).1 ^^ (f t).2
  | k+2,t => back f (k+1) (t+1) ^^ (back f (k+1) t || back f k t)

def measure (f : Stream) : Nat → Nat
  | 0 => 0
  | n+1 => if back f (n+1) 0 then n+1 else measure f n

theorem raw_back (x : Row) (k t : Nat) : back (record x) k t=run x t (-↑k) := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    match k with
    | 0 => simp [back,record]
    | 1 =>
      rw [back,record,record]
      change ((run x t (-1) ^^ (run x t 0 || run x t 1)) ^^
        (run x t 0 || run x t 1))=run x t (-1)
      simp
    | k+2 =>
      rw [back,ih (k+1) (by omega),ih (k+1) (by omega),ih k (by omega),run,
        Rule30.step,localRule,show -(↑(k+1:Nat):Int)-1= -↑(k+2:Nat) by omega,
        show -(↑(k+1:Nat):Int)+1= -↑k by omega]
      simp

theorem back_window {f g : Stream} {B : Nat} (e : ∀s≤B,f s=g s) (k t : Nat)
    (l : t+k≤B) : back f k t=back g k t := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    match k with
    | 0 => rw [back,back,e t l]
    | 1 => rw [back,back,e t (by omega),e _ l]
    | k+2 =>
      rw [back,back,ih (k+1) (by omega) (t+1) (by omega),ih (k+1) (by omega) t (by omega),
        ih k (by omega) t (by omega)]

theorem finite {f g : Stream} {B : Nat} (e : ∀s≤B,f s=g s) : measure f B=measure g B := by
  induction B with
  | zero => rfl
  | succ n ih =>
    rw [measure,measure,back_window e _ 0 (by omega),ih (fun s l => e s (by omega))]

theorem measured {x : Row} {t B : Nat} (a : Edge x (-↑t)) (e : t≤B) :
    measure (record x) B=t := by
  induction B with
  | zero => rw [measure];omega
  | succ n ih =>
    rw [measure,raw_back,run]
    by_cases g : t=n+1
    · subst t
      rw [a.1,if_pos rfl]
    rw [a.2 _ (by omega),if_neg (by decide),ih (by omega)]

theorem elapsed {p : CTS.Program} {w : Word} {t B : Nat} (h : t≤B) :
    measure (record (run (ready p w) t)) B=t :=
  measured (ready_west p w t) h

theorem clash {p : CTS.Program} {u v : Word} {s t B : Nat}
    (a : s≤B) (b : t≤B) (d : s≠t) :
    ∃i≤B,record (run (ready p u) s) i≠record (run (ready p v) t) i := by
  apply Classical.byContradiction
  intro no
  have h : ∀i≤B,record (run (ready p u) s) i=record (run (ready p v) t) i := by
    intro i l
    exact Classical.byContradiction (fun e => no ⟨i,l,e⟩)
  have g := finite h
  rw [elapsed a,elapsed b] at g
  exact d g

end Rule30.DoubleRelay.Bobbin.Track.Origin
