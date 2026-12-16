import Rule30.QueueVetoBobbinEdit

/-! The separate one-cell crossing veto prevents all later
reports, including on the active branch. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192
open Frontier.Dual (Loaded later)
open Watched (alarm)

variable (w : Word) (k : Nat)

theorem timing :
    visit w k≤land w.length k ∧
    land w.length k=visit w k+(flight w.length-lag w k) := by
  have := (bounds w k).2.2.1
  unfold visit land
  omega

theorem guarded :
    Loaded (view w k (veto w k) (land w.length k)) (cutAt w.length) := by
  have q := received w k
  have h := (timing w k).2
  have g := bounds w k
  rw [h,Ruler.add] at q
  rw [h,veto,flow _ _ (follows w k _)]
  constructor
  intro i l
  rw [←q.lower _ l,frame,frame]
  apply light_cone
  intro j _ z
  rw [changed,if_neg (by rw [distance] at l;omega)]

theorem raised :
    let y := view w k (veto w k) (land w.length k)
    (y (cutAt w.length) || y (cutAt w.length+1))=true := by
  obtain ⟨a,_,b,l,h⟩ := bounds w k
  dsimp only
  rw [(timing w k).2,veto,flow _ _ (follows w k _)]
  apply Window.drive _ _ _ (-2*↑(lag w k)) (by rw [distance];omega)
  · intro i r s
    rw [changed,if_neg (by omega)]
    exact blank w k _ i r s
  rw [changed,changed,visit,←impact,levels w k _ a b _ (by omega) (by omega),
    levels w k _ a b _ (by omega) (by omega)]
  split <;> split <;> first | omega | cases parity w <;> rfl

def hub (n k : Nat) : Int := 41*↑(links n k)

theorem mountVeto :
    Coupler.Panel (veto w k (trigger w.length k)) (hub w.length k) ∧
    veto w k (trigger w.length k) (hub w.length k+31)=true := by
  let n := w.length
  have u := (guarded w k).panel
  have z := (guarded w k).output.trans (raised w k)
  have f (s : Nat) : veto w k (land n k+s)=run (veto w k (land n k)) s :=
    later (follows w k (visit w k)) _ _ (timing w k).1
  rw [←flow w k f,←trigger] at u z
  have e : point w k (trigger n k) (cutAt n-3-31)=hub n k := by
    unfold point shift station hub n;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    have v := u.1 i
    rw [view,show point w k (trigger n k) (cutAt n-3-31-↑i)=hub n k-↑i by
      unfold point at e ⊢;omega] at v
    exact v
  · intro i l
    have v := u.2 i l
    rw [view,show point w k (trigger n k) (cutAt n-3-31+1+↑i)=hub n k+1+↑i by
      unfold point at e ⊢;omega] at v
    exact v
  rw [view,show point w k (trigger n k) (cutAt n-3)=hub n k+31 by
    unfold point at e ⊢;omega] at z
  exact z

theorem suppressed (t : Nat) : ¬alarm.fires (veto w k t) := by
  let n := w.length
  let r := visit w k
  let d := trigger n k
  let l := links n k
  have h : r≤d := Nat.le_trans (timing w k).1 (Nat.le_add_right _ _)
  have m : d<l := Nat.lt_succ_self _
  obtain ⟨a,g⟩ := mountVeto w k
  by_cases q : t<r
  · rw [veto,changeAt,Frontier.Trace.edit,if_pos q]
    exact noPremature w k t (Nat.lt_of_lt_of_le q (Nat.le_trans h (Nat.le_add_right _ _)))
  rw [atZero,show (0:Int)=hub n k-41*↑l by unfold hub l;omega]
  by_cases e : t<d
  · rw [show trigger w.length k=r+(d-r) by change d=_;omega,
      veto,follows w k r] at a
    obtain ⟨_,_,_,b⟩ := Copper.clean a.1 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) m)
    rw [show t=r+(t-r) by omega,veto,follows w k _]
    exact b _ (by omega)
  rw [show t=d+(t-d) by omega,veto,later (follows w k r) d (t-d) h]
  exact (a.block g).1 _ _

end Rule30.QueueVeto.Bobbin
