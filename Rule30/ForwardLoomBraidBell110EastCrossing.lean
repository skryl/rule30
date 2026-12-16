import Rule30.ForwardLoomBraidBell110EastCheck

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Cert (asOps spacer)

theorem preSafe : Cert.Safe pre := by
  have a : Cert.Safe [Bell110.receive,outward] := by
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Bell110.safeReceive
    exact safeOut
  have b : Cert.Safe [spacer] := by
    intro v h
    rw [List.mem_singleton] at h
    rw [h]
    exact Cert.spacerSafe
  exact (a.add (Cert.batchSafe Holly.Home.outgoing)).add b

theorem postSafe : Cert.Safe post := by
  have a : Cert.Safe [op,Bell110.send] := by
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact safe
    exact Bell110.safeSend
  exact a.add preSafe

theorem endWord : Has (arm deck) (-60) 60 Cert.finish := by
  have h : ∀i : Fin 60,Cert.finish.testBit i.val=Holly.Home.low (-60+↑i.val) := by decide +kernel
  intro i l
  rw [arm,if_neg (by omega)]
  exact h ⟨i,l⟩

theorem loaded : LeftEq deck (Cert.control pre (arm deck)) := by
  rw [pre,Cert.cat,Cert.cat,Cert.batch]
  apply installed.trans
  apply Cert.equalOp Bell110.safeReceive
  apply Cert.equalOp safeOut
  intro i l
  exact Holly.Home.batchSame _ Holly.Home.outgoing l
    (fun j _ r => Cert.padding (arm deck) j r)

variable {x : Row} {d : Bool}

theorem Live.preCheck (h : Live x d) :
    Has (view x (-9)) (-1874) 1874 beginRow ∧
    ∀i : Nat,i<1005 → track.testBit i=run (view x (-9)) i (-869) :=
  Cert.checked preSafe preOk (h.1.trans loaded) endWord

theorem Live.postCheck (h : Live x true) :
    Has (face x) (-1913) 1913 returnRow ∧
    ∀i : Nat,i<1029 → (track>>>10055).testBit i=run (face x) i (-884) :=
  Cert.checked postSafe postOk
    (h.round.front.1.trans (Cert.equalOp safe (Cert.equalOp Bell110.safeSend loaded))) endWord

def crest (x : Row) := Ruler.frame (active x) 8169

theorem atCrest (x : Row) : crest x=view (run x 9174) 7351 := by
  funext j
  rw [crest,Ruler.frame,active,view_run,←run_add,view,view]
  congr 1 <;> omega

theorem Live.filled (h : Live x true) :
    Has (Ruler.frame (crest x) 881) (-10139) 1911 returnRow := by
  intro i l
  have p := h.postCheck.1 i (by omega)
  rw [←arrived,sample,view] at p
  rw [crest,←Ruler.add,Ruler.frame]
  rw [show (-10139:Int)+↑i+↑(8169+881:Nat)=824+(-1913+↑i) by omega]
  exact p

theorem Live.edgeCheck (h : Live x true) :
    Has (crest x) (-10139) 1911 crestRow ∧
    ∀i : Nat,i<881 → (track>>>9174).testBit i=run (crest x) i (-8229) := by
  apply Cert.fenced edgeOk (by decide) (by decide) _ h.filled
  intro r l
  rw [crest,←Ruler.add]
  exact h.round.launch.pairs (by omega)

theorem Live.hears (h : Live x d) (u : Nat) (l : u≤8168) :
    run x (1005+u) sensor=Holly.Home.beat (kind d) u := by
  have p := extended (active x) u (-60-↑u) (by omega)
  rw [Ruler.frame,Ruler.frame,show (-60:Int)-↑u+↑u= -60 by omega,h.round.launch.full.beat] at p
  rw [active,view_run,←run_add,view] at p
  exact p

end Rule30.ForwardLoom.Braid.Bell110Dock.East
