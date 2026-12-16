import Rule30.DoubleRelayBobbinTrackSoloWord

/-! Single integer, single physical bit. The partial-append and post-boundary formats coincide at the exact end of the initial word. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

open Retry.Sparse hiding cursor
open Retry.Sparse.Single (credit cursor)

def date (p : CTS.Program) (g n : Nat) := tick p g (3*n+1)

def query (p : CTS.Program) (g z : Nat) := date p g (Single.address z)

/-- One genuine column bit and a calibration fixed by the address
and elapsed strobe phase. The second aperture is never used. -/
def bit (p : CTS.Program) (g n u : Nat) (x : Bool) :=
  x ^^ expected p g (3*n+1) (phase (3*n) (u/(Queue.panel p).P))

def turn (p : CTS.Program) (g : Nat) (f : End.Code) (z : Nat) (x : Bool) : Bool × Nat :=
  let n := Single.address z
  if complete f z then
    let c := Single.late p n z
    let b := bit p g n c.nominal x
    (b,cursor p (Retry.Reader.move (Queue.panel p) (Retry.Reader.register p) (3*n) c (some b)))
  else
    let a := Single.early p n z
    let b := bit p g n a.base x
    (b,credit p (n+1) (charge p (3*n) a b))

variable {p : CTS.Program} {w : Word} {n z g u : Nat} {f : End.Code} {C : Column} {b : Bool}

theorem read (h : atSite p g C (3*n) u=some b) :
    bit p g n u (C (date p g n))=b := by
  unfold atSite inspect at h
  dsimp only at h
  change compareAt p g C (3*n+1) (phase (3*n) (u/(Queue.panel p).P))=b
  split at h
  · next a => rw [a,Option.some.inj h]
  next a =>
    split at h
    · rw [Bool.eq_false_iff.mpr a,Option.some.inj h]
    contradiction

local notation "F" r => column (seat r (Encoding.row (Queue.code p) w))

theorem step (a : f.accept w) (h : Valid p w n z) (e : Retry.tape p w n≠[]) (g : Nat) :
    let y := turn p g f z ((F g) (query p g z))
    some y.1=(Retry.tape p w n).head? ∧ Valid p w (n+1) y.2 := by
  have atn := h.count
  have ends := h.boundary a
  dsimp only [query,turn]
  rw [atn]
  cases h with
  | @first r h l =>
    have k : (w.drop n).head?≠none := by
      rw [Ne,List.head?_eq_none_iff,List.drop_eq_nil_iff]
      omega
    obtain ⟨b,v⟩ := Option.ne_none_iff_exists'.mp k
    have d := (original p w h g).trans v
    obtain ⟨j,r'⟩ := still_live p w h g d
    rw [if_neg (fun t => Nat.not_le_of_lt l (ends.mp t)),Single.early_eq h]
    dsimp only
    rw [read d]
    exact ⟨j.symm,charged r'⟩
  | later l =>
    obtain ⟨b,v⟩ := Option.ne_none_iff_exists'.mp
      (show (Retry.tape p w n).head?≠none by rwa [Ne,List.head?_eq_none_iff])
    have d : atSite p g (F g) (3*n) (actual p w n).nominal=some b :=
      (current p g w n).trans v
    rw [if_pos (ends.mpr l),Single.late_eq p w n l]
    dsimp only
    rw [read d,←v,Retry.Sparse.advance]
    exact ⟨rfl,.later (by omega)⟩

end Rule30.DoubleRelay.Bobbin.Track.Solo
