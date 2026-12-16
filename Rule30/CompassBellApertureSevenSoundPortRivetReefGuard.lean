import Rule30.CompassBellApertureSevenSoundPortRivetReefTable
import Rule30.CompassBellApertureSevenSoundPortRivetReefEdit
import Rule30.WatchHeadCanalPrime

/-! At phase four of the arriving packet the five Prime request
cells do not suffice by themselves. Changing just their western
neighbor leaves those five cells intact and forces permanent
silence. Both operands four ticks later change. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def Inlet (x : Row) := Lower x 0 4 ∧ Has x 1 17 0x9d43

variable {x : Row}

set_option maxRecDepth 6000 in
theorem carrying (h : Pulse x 41) : Inlet (run x 122) := by
  have u := Prime.sample (w:=0x9d43) (m:=17) (i:=122) h (by decide) (by decide +kernel)
  exact ⟨(h.transfer.1.1 122 (by decide)).1.phase (by decide),u⟩

set_option maxRecDepth 6000 in
theorem operands (h : Pulse x 41) :
    (run x 126 2,run x 126 3,run x 126 4)=(true,true,false) := by
  have u := Prime.sample (w:=6) (m:=4) (i:=126) h (by decide) (by decide +kernel)
  exact Prod.ext (u 1 (by decide)).symm
    (Prod.ext (u 2 (by decide)).symm (u 3 (by decide)).symm)

theorem Inlet.data (h : Inlet x) :
    x 3=false ∧ Prime.packet 0 x=Prime.request ∧
      Prime.packet 0 (probe x 3)=Prime.request := by
  have e : Prime.packet 0 x=Prime.request := Prime.readAt (b:=0) (m:=17) (w:=0x9d43) h.2 (by decide)
  refine ⟨(h.2 2 (by decide)).symm,e,?_⟩
  rw [←e]
  simp [Prime.packet,probe,Sentry.flip,Tower.trial]

theorem Inlet.edited (h : Inlet x) : Lower (probe x 3) 0 4 ∧ Band (probe x 3) (guard 0) := by
  refine ⟨?_,0x9d47,by decide,?_⟩
  · intro i
    rw [probe,Sentry.flip,Tower.trial,if_neg (by omega),h.1]
  have tab : ∀i:Fin 17,(0x9d47:Nat).testBit i.val=
      if i.val=2 then true else (0x9d43:Nat).testBit i.val :=
    by decide +kernel
  intro i l
  simp only [probe,Sentry.flip,Tower.trial,show (1:Int)+↑i=3 ↔ i=2 by omega,←h.2 _ l,h.data.1,Bool.not_false]
  exact tab ⟨i,l⟩

theorem Inlet.veto (h : Inlet x) :
    let y := probe x 3
    (∀t,¬hit (run y t) 0) ∧
    (run y 4 2,run y 4 3,run y 4 4)=(false,false,true) ∧
    Ready (run y 4) ∧ Quiet (run y 4) ∧ Steady (run y 4) := by
  let y := probe x 3
  obtain ⟨u,v⟩ := h.edited
  obtain ⟨a,b⟩ := walk guard u v (k:=9) (fun i l=>guardTable ⟨i,l⟩)
  obtain ⟨g,p⟩ := walk guard u v (k:=4) (fun i l=>guardTable ⟨i,by omega⟩)
  have d := safePath a (b.lock a.2 guardSaves.2)
  have c := p.face guardSaves.1
  have j : run y 4 3=false := (c 2 (by decide)).symm
  have r : Ready (run y 4) := ⟨g.2,(c 0 (by decide)).symm,by simp [j]⟩
  exact ⟨d,Prod.ext (c 1 (by decide)).symm (Prod.ext j (c 3 (by decide)).symm),r,
    quietOf r (fun t=>by rw [←run_add];exact d _)⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
