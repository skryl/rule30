import Rule30.ForwardLoomBraidBell110EastRest

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

variable {x : Row}

theorem Idle.profile (h : Idle x) (y : Row) (v : Live y true) (t : Nat) (l : t<11084) :
    run x t sensor=run y t sensor := by
  by_cases a : t<1005
  · have r := (Cert.checked preSafe preOk (h.1.trans loaded) endWord).2 t a
    have z := v.preCheck.2 t a
    rw [view_run,view] at r z
    exact r.symm.trans z
  by_cases b : t<9174
  · let u := t-1005
    have m : u≤8168 := by unfold u;omega
    have p := extended (active x) u (-60-↑u) (by omega)
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,h.full.beat] at p
    rw [active,view_run,←run_add,view] at p
    rw [show t=1005+u by unfold u;omega,v.hears _ m]
    have e : Holly.Home.beat 5 u=Holly.Home.beat (kind true) u := by
      rw [Holly.Home.beat,Holly.Home.beat,if_neg (fun j => (by decide : (5:Holly.Value)≠0) j.1),
        if_neg (fun j => (by decide : kind true≠0) j.1)]
    exact p.trans e
  have c := Cert.checked postSafe postOk (y:=arm deck)
    (h.front.1.trans (Cert.equalOp safe (Cert.equalOp Bell110.safeSend loaded))) endWord
  have endEq : Has (Ruler.frame (crest x) 881) (-10139) 1911 returnRow := by
    intro i u
    have p := c.1 i (by omega)
    rw [←East.arrived,sample,view] at p
    rw [crest,←Ruler.add,Ruler.frame]
    rw [show (-10139:Int)+↑i+↑(8169+881:Nat)=824+(-1913+↑i) by omega]
    exact p
  have eq := v.finish (t:=t) (by omega) l
  rw [←eq]
  by_cases d : t<10055
  · have p := Cert.fenced edgeOk (by decide) (by decide) (by
      intro r k
      rw [crest,←Ruler.add]
      exact h.pairs (by omega)) endEq
    have z := p.2 (t-9174) (by omega)
    rw [Nat.testBit_shiftRight,atCrest,view_run,←run_add,view,Nat.add_sub_of_le (by omega)] at z
    exact z.symm
  have z := c.2 (t-10055) (by omega)
  rw [Nat.testBit_shiftRight,face,view_run,←run_add,view,Nat.add_sub_of_le (by omega)] at z
  exact z.symm

theorem Idle.quiet (h : Idle x) (t : Nat) : ¬mark x t ∧ ¬alarm x t := by
  have v := initial (fun _ => false)
  have l : t%period<period := Nat.mod_lt _ (by decide)
  have w : ¬mark x t := by
    intro g
    have r := (split x (period*(t/period)) (t%period)).mp (by rwa [Nat.div_add_mod])
    apply v.quiet l
    intro i
    change run _ _ _=_
    unfold period at l
    rw [←(h.forever (t/period)).profile _ v _ (by unfold period;omega)]
    exact r i
  exact ⟨w,fun a => w (Cert.implies a)⟩

theorem quietForever (east : Row) (t : Nat) :
    ¬mark (rest east) t ∧ ¬alarm (rest east) t := (idle east).quiet t

end Rule30.ForwardLoom.Braid.Bell110Dock.East
