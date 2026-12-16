import Rule30.ForwardLoomBraidBell110LatchCheck

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
theorem postSafe : Cert.Safe post := by
  have a : Cert.Safe [op,Bell110.send] := by
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact safe
    exact Bell110.safeSend
  exact a.add preSafe

theorem resumes : LeftEq (wire deck) (Cert.control post (panel (wire deck))) :=
  Cert.equalOp safe (Cert.equalOp Bell110.safeSend (installed.trans (Link.loaded _)))

variable {x : Row} {p : Bool} {m : Mode}

theorem Live.postCheck (h : Live x (Latch.label p)) :
    Has (face x) (-1914) 1914 returnRow ∧
    ∀i : Nat,i<1030 → (track>>>10055).testBit i=run (face x) i (-884) :=
  Cert.checked postSafe postOk (h.round.front.trans resumes) (Link.endWord (endsPanel _))

theorem Live.filled (h : Live x (Latch.label p)) :
    Has (Ruler.frame (crest x) 881) (-10140) 1912 returnRow := by
  intro i l
  have a := h.postCheck.1 i (by omega)
  rw [←arrived,sample,view] at a
  rw [crest,←Ruler.add,Ruler.frame]
  rw [show (-10140:Int)+↑i+↑(8169+881:Nat)=824+(-1914+↑i) by omega]
  exact a

theorem Live.edgeCheck (h : Live x (Latch.label p)) :
    Has (crest x) (-10140) 1912 crestRow ∧
    ∀i : Nat,i<881 → (track>>>9174).testBit i=run (crest x) i (-8229) := by
  apply Cert.fenced edgeOk (by decide) (by decide) _ h.filled
  intro r l
  rw [crest,←Ruler.add]
  exact h.round.pairs (by omega)

theorem Live.hears (h : Live x (Latch.label p)) (u : Nat) (l : u≤8168) :
    run x (1005+u) sensor=Holly.Home.beat 1 u := by
  have a := extended (active x) u (-60-↑u) (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,h.atStation.full.beat] at a
  rw [active,view_run,←run_add,view] at a
  have e : Holly.Home.beat (labelOf (phase (Latch.label p))) u=Holly.Home.beat 1 u := by
    cases p
    · rfl
    rw [Holly.Home.beat,Holly.Home.beat,if_neg (fun g =>
      (by decide : labelOf (phase (Latch.label true))≠0) g.1),
      if_neg (fun g => (by decide : (1:Holly.Value)≠0) g.1)]
  exact a.trans e

theorem Live.finish (h : Live x (Latch.label p)) {t : Nat} (l : 9162≤t) (u : t<11085) :
    track.testBit t=run x t sensor := by
  by_cases b : t<9174
  · have z := endsLocal ⟨t-9162,by omega⟩
    change track.testBit (9162+(t-9162))=Holly.Home.beat 1 (8157+(t-9162)) at z
    rw [←h.hears _ (by omega),Nat.add_sub_of_le l,show 1005+(8157+(t-9162))=t by omega] at z
    exact z
  by_cases c : t<10055
  · have z := h.edgeCheck.2 (t-9174) (by omega)
    rw [Nat.testBit_shiftRight,atCrest,view_run,←run_add,view,Nat.add_sub_of_le (by omega)] at z
    exact z
  have z := h.postCheck.2 (t-10055) (by omega)
  rw [Nat.testBit_shiftRight,face,view_run,←run_add,view,Nat.add_sub_of_le (by omega)] at z
  exact z

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
