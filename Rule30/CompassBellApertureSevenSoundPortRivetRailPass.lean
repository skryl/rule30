import Rule30.CompassBellApertureSevenSoundPortRivetRailControl

/-! At seven ticks the two cells below the last input are
always 10. The third is the complement of the gate result.
A flip of that third cell leaves all subsequent controls intact
and reverses the delivered register. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail
open Center.Reverse (short)
open Center.Reverse renaming word → window
open Watched.Control.Motion.Vault.Ray renaming walk → flow

variable {m : Int} {p : Op} {x y : Row}

theorem mask7 : ∀a b : Bool,∀u : Fin 8,
    let z:=flow (plate (a,b)+2^14*u.val) 7
    z.testBit 0=true ∧ z.testBit 1=false ∧ z.testBit 2=(!act (a,b) (u.val.testBit 0)) := by
  decide +kernel

theorem Ready.last (h : Ready x m p) :
    run x 7 (m-7)=true ∧ run x 7 (m-6)=false ∧ run x 7 (m-5)=(!act p (x m)) := by
  have a := mask7 p.1 p.2 ⟨window x m 3,short ..⟩
  dsimp only at a
  rw [Center.word_bit _ _ (by decide : 0<3),Int.natCast_zero,Int.add_zero] at a
  have e (i : Nat) (l : i<3) := Cable.Dual.Guard.reading x (m-14) 7
    (show i+2*7<17 by omega)
  have k : window x (m-14) 17=plate p+2^14*window x m 3 := by
    rw [Cable.Dual.Guard.splitWord _ _ 14 3,h,show m-14+↑(14:Nat)=m by omega]
  rw [←k,e 0 (by decide),e 1 (by decide),e 2 (by decide),
    show m-14+↑(7:Nat)+↑(0:Nat)=m-7 by omega,
    show m-14+↑(7:Nat)+↑(1:Nat)=m-6 by omega,
    show m-14+↑(7:Nat)+↑(2:Nat)=m-5 by omega] at a
  exact a

theorem Ready.cross (h : Ready x m p) :
    let y:=run (Sentry.flip (run x 7) (m-5)) 1
    Below y (run x 8) (m-6) ∧ y (m-6)=(!act p (x m)) := by
  have w : ∀i<m-5,Sentry.flip (run x 7) (m-5) i=run x 7 i := by
    intro i l
    rw [Sentry.flip,Tower.trial,if_neg (by omega)]
  refine ⟨fun i l=>Pin.west w 1 i (by omega),?_⟩
  dsimp only
  rw [run,run,Rule30.step,show m-6-1=m-7 by omega,show m-6+1=m-5 by omega,w _ (by omega),
    w _ (by omega),Sentry.flip,Tower.trial,if_pos rfl,h.last.1,h.last.2.1,h.last.2.2]
  simp [localRule]

theorem remaining {qs : Program} (h : Below x (panel qs m y) m) :
    Below (run x (ticks qs)) y (station m qs) ∧
    run x (ticks qs) (station m qs)=evaluate qs (x m) := by
  have e : board qs m y x=x := by
    funext i
    rw [board,join]
    split
    · exact (h _ (by assumption)).symm
    rfl
  have z := arrive qs m y x
  rwa [e] at z

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
