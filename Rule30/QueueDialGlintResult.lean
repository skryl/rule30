import Rule30.QueueDialGlintPath
import Rule30.QueueDialGlintBudget
import Rule30.QueueDialGlintSnapshot

/-! Every command starts on an ordinary row. The only alarm is the
empty answer at entry. These are external simultaneous observations,
with an unbounded list of marked rays and transient saved bits.
No autonomous Rule 30 selector or local alarm is assumed or obtained. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line

variable (p : CTS.Program)

def alarm (x : Row) (m n t : Nat) :=
  path p x m n t ∧ ∃z,pick x t z ∧ read x t z=none

def report (x : Row) (i : Int) (n t : Nat) :=
  Anchor.left x i ∧ ∃m : Nat,Anchor.right x (i+↑m) ∧ alarm p (Anchor.localRow x (i+↑m)) m n t

def halts (x : Row) := ∃i n t,report p x i n t

variable (w : Word) (j : Int)

theorem located (i : Int) (n t : Nat) :
    report p (Anchor.move (Anchor.code.row w) j) i n t ↔
      i=j ∧ alarm p (seed w) (Anchor.span w) n t := by
  rw [report,Anchor.west]
  apply and_congr_right
  intro e;subst i
  constructor
  · rintro ⟨m,g,h⟩
    rw [Anchor.east] at g
    rw [show m=Anchor.span w by omega,Anchor.aligned] at h;exact h
  exact fun h => ⟨Anchor.span w,(Anchor.east ..).mpr rfl,by rw [Anchor.aligned];exact h⟩

theorem exact (i : Int) (n t : Nat) :
    report p (Anchor.move (Anchor.code.row w) j) i n t ↔
      i=j ∧ (∀a<n,flow p w a≠[]) ∧ flow p w n=[] ∧ t=2^(3*n)*2 := by
  rw [located]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,z,y,f⟩
    obtain ⟨g,rfl⟩ := (invariant ..).mp h
    rw [decoded _ _ _ _ y,List.head?_eq_none_iff] at f
    exact ⟨g,f,by rw [f];rfl⟩
  rintro ⟨g,f,rfl⟩
  have h := reaches p w n g
  rw [f] at h
  have a := selected w (release (3*n) []) (3*n+1) 0 (by simp [release,body,Nat.pow_succ])
  exact ⟨h,_,a,decoded _ _ _ _ a⟩

theorem once {i k : Int} {n t m u : Nat}
    (g : report p (Anchor.move (Anchor.code.row w) j) i n t)
    (h : report p (Anchor.move (Anchor.code.row w) j) k m u) :
    i=k ∧ n=m ∧ t=u := by
  obtain ⟨rfl,l,e,rfl⟩ := (exact ..).mp g
  obtain ⟨rfl,a,f,rfl⟩ := (exact ..).mp h
  have z : n=m := Nat.le_antisymm (Nat.le_of_not_gt (fun b => l m b f))
    (Nat.le_of_not_gt (fun b => a n b e))
  subst m;exact ⟨rfl,rfl,rfl⟩

theorem agrees :
    halts p (Anchor.move (Anchor.code.row w) j) ↔
      Anchor.halts p (Anchor.move (Anchor.code.row w) j) := by
  constructor
  · rintro ⟨i,n,t,g⟩
    obtain ⟨rfl,l,e,_⟩ := (exact ..).mp g
    exact ⟨_,n,_,(Anchor.exact ..).mpr ⟨rfl,l,e,rfl⟩⟩
  rintro ⟨i,n,t,g⟩
  obtain ⟨rfl,l,e,_⟩ := (Anchor.exact ..).mp g
  exact ⟨_,n,_,(exact ..).mpr ⟨rfl,l,e,rfl⟩⟩

theorem fixed (a : Two.CM.Table) (s : Two.CM.State) (k : Int) :
    halts Penta.Fixed.source (Anchor.move (Anchor.code.row (Penta.CM.input a s)) k) ↔
      Two.CM.Terminates a s :=
  (agrees ..).trans (Anchor.fixed a s k)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
