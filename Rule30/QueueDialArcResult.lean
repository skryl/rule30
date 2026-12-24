import Rule30.QueueDialArcPath
import Rule30.QueueDialArcMemory

/-! The alarm is a record at entry followed by the low pulse
ratio. Its exact time is twice Glint's report time. This is still
an external system with a global first-difference search and
unbounded marker separations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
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
  ∃s q f,path p x m n s q f ∧ stop x q f s t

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
      i=j ∧ (∀a<n,flow p w a≠[]) ∧ flow p w n=[] ∧ t=2^(3*n)*4 := by
  rw [located]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s,q,f,h,e⟩
    obtain ⟨l,rfl,g⟩ := sound p w n _ q f h
    exact ⟨l,(stopped w g _ _).mp e⟩
  rintro ⟨g,f,rfl⟩
  obtain ⟨q,k,h⟩ := reaches p w n g
  exact ⟨_,q,k,h,(stopped w (sound p w n _ q k h).2.2 _ _).mpr ⟨f,rfl⟩⟩

theorem once {i k : Int} {n t m u : Nat}
    (g : report p (Anchor.move (Anchor.code.row w) j) i n t)
    (h : report p (Anchor.move (Anchor.code.row w) j) k m u) :
    i=k ∧ n=m ∧ t=u := by
  obtain ⟨rfl,l,e,rfl⟩ := (exact ..).mp g
  obtain ⟨rfl,a,f,rfl⟩ := (exact ..).mp h
  have z : n=m := Nat.le_antisymm (Nat.le_of_not_gt (fun b => l m b f))
    (Nat.le_of_not_gt (fun b => a n b e))
  subst m;exact ⟨rfl,rfl,rfl⟩

theorem doubled (i : Int) (n t : Nat) :
    report p (Anchor.move (Anchor.code.row w) j) i n t ↔
      ∃u,Glint.report p (Anchor.move (Anchor.code.row w) j) i n u ∧ t=2*u := by
  simp only [exact,Glint.exact]
  constructor
  · rintro ⟨e,l,f,rfl⟩
    exact ⟨_,⟨e,l,f,rfl⟩,by omega⟩
  rintro ⟨u,⟨e,l,f,rfl⟩,rfl⟩
  exact ⟨e,l,f,by omega⟩

theorem agrees :
    halts p (Anchor.move (Anchor.code.row w) j) ↔
      Glint.halts p (Anchor.move (Anchor.code.row w) j) := by
  constructor
  · rintro ⟨i,n,t,g⟩
    obtain ⟨u,f,_⟩ := (doubled ..).mp g
    exact ⟨i,n,u,f⟩
  rintro ⟨i,n,t,g⟩
  exact ⟨i,n,_,(doubled ..).mpr ⟨t,g,rfl⟩⟩

theorem fixed (a : Two.CM.Table) (s : Two.CM.State) (k : Int) :
    halts Penta.Fixed.source (Anchor.move (Anchor.code.row (Penta.CM.input a s)) k) ↔
      Two.CM.Terminates a s :=
  (agrees ..).trans (Glint.fixed a s k)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
