import Rule30.ForwardLoomBraidBell110EastCrossing

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

variable {x : Row} {d : Bool} {t : Nat}

theorem Live.start (h : Live x d) (l : t<1017) :
    track.testBit t=run x t sensor := by
  by_cases b : t<1005
  · have z := h.preCheck.2 t b
    rw [view_run,view] at z
    exact z
  have z := (ends ⟨t-1005,by omega⟩ d).1
  change track.testBit (1005+(t-1005))=Holly.Home.beat (kind d) (t-1005) at z
  rw [←h.hears _ (by omega),Nat.add_sub_of_le (by omega)] at z
  exact z

theorem Live.finish (h : Live x true) (l : 9162≤t) (u : t<11084) :
    track.testBit t=run x t sensor := by
  by_cases b : t<9174
  · have z := (ends ⟨t-9162,by omega⟩ true).2
    change track.testBit (9162+(t-9162))=Holly.Home.beat (kind true) (8157+(t-9162)) at z
    rw [←h.hears _ (by omega),Nat.add_sub_of_le l,show 1005+(8157+(t-9162))=t by omega] at z
    exact z
  by_cases c : t<10055
  · have z := h.edgeCheck.2 (t-9174) (by omega)
    rw [Nat.testBit_shiftRight,atCrest,view_run,←run_add,view,Nat.add_sub_of_le (by omega)] at z
    exact z
  have z := h.postCheck.2 (t-10055) (by omega)
  rw [Nat.testBit_shiftRight,face,view_run,←run_add,view,Nat.add_sub_of_le (by omega)] at z
  exact z

theorem Live.early (h : Live x d) (u : t<9162) :
    mark x t ↔ t=1321 ∧ d=false := by
  by_cases l : t<1005
  · have g : ¬mark x t := by
      intro b
      apply clear t (by omega)
      intro i
      rw [h.start (by omega)]
      exact b i
    simp [g,show t≠1321 by omega]
  have v := starts d (fun _ => false)
  have q : mark x t ↔ mark (Bell110Dock.board d (fun _ => false)) t := by
    apply forall_congr'
    intro i
    change run x (t+i.val) sensor=_ ↔ run _ (t+i.val) _=_
    rw [show t+i.val=1005+(t+i.val-1005) by omega,h.hears _ (by omega),v.hears _ (by omega)]
    rfl
  rw [q,Cert.vertical v,Nat.mod_eq_of_lt (by omega)]

theorem Live.quiet (h : Live x true) (u : t<period) : ¬mark x t := by
  unfold period at u
  by_cases b : t<9162
  · simp [h.early b]
  intro q
  apply clear t u
  intro i
  rw [h.finish (by omega) (by omega)]
  exact q i

theorem Live.shows (h : Live x false) :
    Cert.detector.fires (run x 1321) := by
  have a : Holly.Home.Trigger (extension (active x)) 0 := h.round.launch.full
  have r0 := a.raw.after 316 (m:=363) (by decide)
  rw [Cert.fires]
  intro i l
  have r := r0 (344+i) (by omega)
  rw [show (-732:Int)+↑(316:Nat)+↑(344+i:Nat)= -72+↑i by omega] at r
  have p := extended (active x) 316 (-388+↑i) (by omega)
  rw [Ruler.frame,Ruler.frame,show (-388:Int)+↑i+↑(316:Nat)= -72+↑i by omega,
    active,view_run,←run_add,view,show (-818:Int)+(-72+↑i)= -890+↑i by omega] at p
  exact (Cert.seen ⟨i,l⟩).symm.trans (r.trans p.symm)

end Rule30.ForwardLoom.Braid.Bell110Dock.East
