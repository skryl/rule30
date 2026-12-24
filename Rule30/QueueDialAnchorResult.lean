import Rule30.QueueDialAnchorPath

/-! An external translation-covariant report. The receiver location
is determined by the high cells in the initial row. The search for
a report may range over all sites, with exactly one possible site
on each prepared input. No input-dependent origin is supplied.
The unbounded comparison and filter networks are still external. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line

variable (p : CTS.Program)

def report (x : Row) (i : Int) (n u : Nat) :=
  left x i ∧ ∃m : Nat,right x (i+↑m) ∧ hit p (localRow x (i+↑m)) m n u

def halts (x : Row) := ∃i n u,report p x i n u

variable (w : Word) (j : Int)

theorem located (i : Int) (n u : Nat) :
    report p (move (code.row w) j) i n u ↔
      i=j ∧ hit p (seed w) (span w) n u := by
  rw [report,west]
  apply and_congr_right
  intro e;subst i
  constructor
  · rintro ⟨m,g,h⟩
    rw [east] at g
    rw [show m=span w by omega,aligned] at h;exact h
  exact fun h => ⟨span w,(east ..).mpr rfl,by rw [aligned];exact h⟩

theorem exact (i : Int) (n u : Nat) :
    report p (move (code.row w) j) i n u ↔
      i=j ∧ (∀a<n,flow p w a≠[]) ∧ flow p w n=[] ∧
        u=3*span w+6*(2^(3*n)*2)+6*n := by
  rw [located,shared]
  simp only [Sieve.exact]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,⟨l,h,rfl⟩,rfl⟩
    exact ⟨l,h,by unfold span;omega⟩
  rintro ⟨l,h,rfl⟩
  exact ⟨_,⟨l,h,rfl⟩,by unfold span;omega⟩

theorem unique {i k : Int} {n u m v : Nat}
    (g : report p (move (code.row w) j) i n u)
    (h : report p (move (code.row w) j) k m v) :
    i=k ∧ n=m ∧ u=v := by
  obtain ⟨rfl,l,e,rfl⟩ := (exact ..).mp g
  obtain ⟨rfl,a,f,rfl⟩ := (exact ..).mp h
  have z : n=m := Nat.le_antisymm (Nat.le_of_not_gt (fun b => l m b f))
    (Nat.le_of_not_gt (fun b => a n b e))
  subst m;exact ⟨rfl,rfl,rfl⟩

theorem agrees :
    halts p (move (code.row w) j) ↔ Sieve.halts p (Orbit.code.row w) := by
  constructor
  · rintro ⟨i,n,u,h⟩
    obtain ⟨t,g,_⟩ := (shared ..).mp ((located ..).mp h).2
    exact ⟨n,t,g⟩
  rintro ⟨n,t,g⟩
  exact ⟨j,n,_,(located ..).mpr ⟨rfl,(shared ..).mpr ⟨t,g,rfl⟩⟩⟩

theorem fixed (a : Two.CM.Table) (s : Two.CM.State) (k : Int) :
    halts Penta.Fixed.source (move (code.row (Penta.CM.input a s)) k) ↔ Two.CM.Terminates a s :=
  (agrees ..).trans (Sieve.fixed a s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
