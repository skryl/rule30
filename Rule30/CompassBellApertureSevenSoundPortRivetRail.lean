import Rule30.CompassBellApertureSevenSoundPortRivetPinSignal
import Rule30.WatchHeadCanalDualWindow

/-! Two adjacent unrestricted controls at the moving frontier.
Their one-tick Rule 30 combination with the register is copied to
the next register eight ticks from the original row. The entire
new western half is independent of all three cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail
open Center.Reverse (short)
open Center.Reverse renaming word → window
open Center (word_bit)
open Watched.Control.Motion.Vault.Ray renaming walk → flow
open Cable.Dual.Guard (splitWord)

abbrev Op := Bool × Bool
def act (p : Op) (r : Bool) := localRule p.1 p.2 r
def hold : Op := (false,false)
def plate (p : Op) := 3746+4096*p.1.toNat+8192*p.2.toNat
def read (x : Row) (m : Int) : Op := (x (m-2),x (m-1))
def Ready (x : Row) (m : Int) (p : Op) := window x (m-14) 14=plate p
def Below (x y : Row) (m : Int) := ∀i<m,x i=y i

theorem table : ∀a b : Bool,∀u : Fin 8,
    (flow (plate (a,b)+2^14*u.val) 8).testBit 0=act (a,b) (u.val.testBit 0) := by
  decide +kernel

theorem mask : ∀l : Fin 16,∀a b : Bool,∀u : Fin 4,
    flow (l.val+16*(plate (a,b)+2^14*u.val)) 8%16=flow (l.val+16*plate hold) 8%16 := by
  decide +kernel

variable {m : Int} {x y : Row} {p q : Op}

theorem Ready.controls (h : Ready x m p) : read x m=p := by
  unfold Ready at h
  have a := word_bit x (m-14) (show 12<14 by decide)
  have b := word_bit x (m-14) (show 13<14 by decide)
  rw [h,show m-14+↑(12:Nat)=m-2 by omega] at a
  rw [h,show m-14+↑(13:Nat)=m-1 by omega] at b
  rw [read,←a,←b]
  rcases p with ⟨aa,bb⟩
  cases aa <;> cases bb <;> decide +kernel

theorem Ready.raw (h : Ready x m p) : run x 1 (m-1)=act p (x m) := by
  rw [←h.controls,read,act,run,run,Rule30.step,show m-1-1=m-2 by omega,show m-1+1=m by omega]

theorem Ready.value (h : Ready x m p) : run x 8 (m-6)=act p (x m) := by
  have a := table p.1 p.2 ⟨window x m 3,short ..⟩
  have b := Cable.Dual.Guard.reading x (m-14) 8 (show 0+2*8<17 by decide)
  dsimp only at a
  rw [word_bit _ _ (by decide : 0<3),Int.natCast_zero,Int.add_zero] at a
  rw [splitWord _ _ 14 3,h,show m-14+↑(14:Nat)=m by omega,
    show m-14+↑(8:Nat)+↑(0:Nat)=m-6 by omega] at b
  exact b.symm.trans a

theorem Ready.lower (h : Ready x m p) :
    window (run x 8) (m-10) 4=flow (window x (m-18) 4+16*plate hold) 8%16 := by
  rw [show m-10=m-18+↑(8:Nat) by omega,Cable.Dual.Guard.move _ _ 8 (w:=20) (by decide),
    splitWord _ _ 4 16,show m-18+↑(4:Nat)=m-14 by omega,splitWord _ _ 14 2,h,
    show m-14+↑(14:Nat)=m by omega]
  exact mask ⟨window x (m-18) 4,short ..⟩ p.1 p.2 ⟨window x m 2,short ..⟩

theorem Ready.shadow (h : Ready x m p) (g : Ready y m q) (a : Below x y (m-2)) :
    Below (run x 8) (run y 8) (m-6) := by
  intro i l
  by_cases v : i<m-10
  · exact Pin.west a _ _ (by omega)
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=m-10+↑j := ⟨(i-(m-10)).toNat,by omega⟩
  rw [←word_bit (run x 8) (m-10) (show j<4 by omega),
    ←word_bit (run y 8) (m-10) (show j<4 by omega),h.lower,g.lower,
    Cable.Dual.Guard.same (y:=y) (fun i _ s=>a i (by omega))]

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
