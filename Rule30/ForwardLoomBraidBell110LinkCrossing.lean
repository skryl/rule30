import Rule30.ForwardLoomBraidBell110LinkCheck

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

def Ends (y : Row) := ∀j,-60≤j → j<0 → y j=low j
def landing (p : Bool) := if p then low else panel (wire true)

theorem standard : Ends low := by intro j _ _;rfl
theorem endsPanel (z : Row) : Ends (panel z) := by
  intro j u _
  rw [panel,if_neg (by omega)]

theorem endsLanding (p : Bool) : Ends (landing p) := by
  cases p
  · exact endsPanel _
  exact standard

theorem endWord {y : Row} (v : Ends y) : Has y (-60) 60 Cert.finish := by
  intro i l
  rw [v _ (by omega) (by omega)]
  have a : ∀j : Fin 60,Cert.finish.testBit j.val=low (-60+↑j.val) := by decide +kernel
  exact a ⟨i,l⟩

theorem loaded (y : Row) : LeftEq (complete y) (Cert.control pre y) := by
  rw [pre,Cert.cat,Cert.cat,Cert.batch]
  apply Cert.equalOp Bell110.safeReceive
  apply Cert.equalOp safeOut
  intro i l
  exact Holly.Home.batchSame _ Holly.Home.outgoing l
    (fun j _ r => Cert.padding y j r)

theorem finaleSafe (p : Bool) : Cert.Safe (finale p) := by
  have a : Cert.Safe [command p,Bell110.send] := by
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact safeCommand p
    exact Bell110.safeSend
  exact a.add preSafe

theorem resumes (p : Bool) : LeftEq (wire p) (Cert.control (finale p) (landing p)) := by
  have a : next p=complete (landing p) := by cases p <;> rfl
  rw [wire,a]
  exact Cert.equalOp (safeCommand p) (Cert.equalOp Bell110.safeSend (loaded _))

variable {x y : Row} {p : Bool} {s : Phase}

theorem Prime.preCheck (h : Prime x s y) (v : Ends y) :
    Has (view x (-9)) (-1874) 1874 beginRow ∧
    ∀i : Nat,i<1005 → track.testBit i=run (view x (-9)) i (-869) :=
  Cert.checked preSafe preOk (h.1.trans (loaded _)) (endWord v)

theorem Station.postCheck (h : Station x p) :
    Has (face x) (-1913) 1913 (outlet p) ∧
    ∀i : Nat,i<1029 → (trace p>>>10055).testBit i=run (face x) i (-884) :=
  Cert.checked (finaleSafe p) (postVerified p) (h.front.1.trans (resumes p)) (endWord (endsLanding p))

theorem Station.filled (h : Station x p) :
    Has (Ruler.frame (crest x) 881) (-10139) 1911 (outlet p) := by
  intro i l
  have a := h.postCheck.1 i (by omega)
  rw [←arrived,sample,view] at a
  rw [crest,←Ruler.add,Ruler.frame]
  rw [show (-10139:Int)+↑i+↑(8169+881:Nat)=824+(-1913+↑i) by omega]
  exact a

theorem Station.edgeCheck (h : Station x p) :
    Has (crest x) (-10139) 1911 (inlet p) ∧
    ∀i : Nat,i<881 → (trace p>>>9174).testBit i=run (crest x) i (-8229) := by
  apply Cert.fenced (edgeVerified p) (by decide) (by decide) _ h.filled
  intro r l
  rw [crest,←Ruler.add]
  exact h.pairs (by omega)

theorem Station.hears (h : Station x p) (u : Nat) (l : u≤8168) :
    run x (1005+u) sensor=Holly.Home.beat 1 u := by
  have a := extended (active x) u (-60-↑u) (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,h.full.beat] at a
  rw [active,view_run,←run_add,view] at a
  exact a

theorem Station.finish (h : Station x p) {t : Nat} (l : 9162≤t) (u : t<11084) :
    (trace p).testBit t=run x t sensor := by
  by_cases b : t<9174
  · have z := endsLocal p ⟨t-9162,by omega⟩
    change (trace p).testBit (9162+(t-9162))=Holly.Home.beat 1 (8157+(t-9162)) at z
    rw [←h.hears _ (by omega),Nat.add_sub_of_le l,show 1005+(8157+(t-9162))=t by omega] at z
    exact z
  by_cases c : t<10055
  · have z := h.edgeCheck.2 (t-9174) (by omega)
    rw [Nat.testBit_shiftRight,atCrest,view_run,←run_add,view,Nat.add_sub_of_le (by omega)] at z
    exact z
  have z := h.postCheck.2 (t-10055) (by omega)
  rw [Nat.testBit_shiftRight,face,view_run,←run_add,view,Nat.add_sub_of_le (by omega)] at z
  exact z

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
