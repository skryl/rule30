import Rule30.CopperGuardDuetEdit

/-!
At the later crossing a single-site veto blocks every alarm.
The argument works at either leading ray and both polarities.
-/
namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

open Frontier.Dual (Loaded later)
open Watched (alarm)

theorem timing :
    b.visit≤b.land ∧
    b.land=b.visit+(b.flight-b.lag) := by
  have := (b.bounds).2.2.1
  unfold visit land
  omega

theorem guarded :
    Loaded (b.view (b.veto) (b.land)) (b.cut) := by
  have q := b.received
  have h := (b.timing).2
  have g := b.bounds
  rw [h,Ruler.add] at q
  rw [h,veto,flow _ (b.follows _)]
  constructor
  intro i l
  rw [←q.lower _ l,frame,frame]
  apply light_cone
  intro j _ z
  rw [changed,if_neg (by unfold cut at l;omega)]

theorem raised :
    let y := b.view (b.veto) (b.land)
    (y (b.cut) || y (b.cut+1))=true := by
  obtain ⟨a,_,p,l,h⟩ := b.bounds
  dsimp only
  rw [(b.timing).2,veto,flow _ (b.follows _)]
  apply Window.drive _ _ _ (-2*↑(b.lag)) (by unfold cut;omega)
  · intro i r s
    rw [changed,if_neg (by omega)]
    exact b.blank _ i r s
  rw [changed,changed,visit,←impact,b.levels _ a p _ (by omega) (by omega),
    b.levels _ a p _ (by omega) (by omega)]
  split <;> split <;> first | omega | cases b.bad <;> rfl

def hub : Int := 41*↑(b.links)

theorem mountVeto :
    Coupler.Panel (b.veto (b.trigger)) (b.hub) ∧
    b.veto (b.trigger) (b.hub+31)=true := by
  have u := (b.guarded).panel
  have z := (b.guarded).output.trans (b.raised)
  have f (s : Nat) : b.veto (b.land+s)=run (b.veto (b.land)) s :=
    later (b.follows (b.visit)) _ _ (b.timing).1
  rw [←b.flow f,←trigger] at u z
  have e : b.point (b.trigger) (b.cut-3-31)=b.hub := by
    unfold point shift station hub;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    have v := u.1 i
    rw [view,show b.point (b.trigger) (b.cut-3-31-↑i)=b.hub-↑i by
      unfold point at e ⊢;omega] at v
    exact v
  · intro i l
    have v := u.2 i l
    rw [view,show b.point (b.trigger) (b.cut-3-31+1+↑i)=b.hub+1+↑i by
      unfold point at e ⊢;omega] at v
    exact v
  rw [view,show b.point (b.trigger) (b.cut-3)=b.hub+31 by
    unfold point at e ⊢;omega] at z
  exact z

theorem suppressed (t : Nat) : ¬alarm.fires (b.veto t) := by
  let r := b.visit
  let d := b.trigger
  let l := b.links
  have h : r≤d := Nat.le_trans (b.timing).1 (Nat.le_add_right _ _)
  have m : GuardCompact.bound d<l := Nat.lt_succ_self _
  obtain ⟨a,g⟩ := b.mountVeto
  by_cases q : t<r
  · rw [veto,changeAt,Frontier.Trace.edit,if_pos q]
    exact b.noPremature t (Nat.lt_of_lt_of_le q (Nat.le_trans h (show d≤b.due from Nat.le_add_right _ _)))
  rw [atZero,show (0:Int)=b.hub-41*↑l by unfold hub l;omega]
  by_cases e : t<d
  · rw [show b.trigger=r+(d-r) by change d=_;omega,
      veto,b.follows r] at a
    obtain ⟨_,_,_,z⟩ := GuardCompact.clean a.1 (n:=l)
      (show GuardCompact.bound (d-r)<l by unfold GuardCompact.bound at m ⊢;omega)
    rw [show t=r+(t-r) by omega,veto,b.follows _]
    exact z _ (by omega)
  rw [show t=d+(t-d) by omega,veto,later (b.follows r) d (t-d) h]
  exact (a.block g).1 _ _

end Rule30.Copper.GuardDuet.Board
