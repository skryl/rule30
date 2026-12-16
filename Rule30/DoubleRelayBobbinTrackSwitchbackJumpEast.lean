import Rule30.DoubleRelayBobbinTrackSwitchbackJumpSelect

/-! A second finite input may be placed east of the generated sample's
light cone. The earlier choices and first selected instruction do
not change, and the later question still reads the actual new orbit. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}
namespace Pilot
open Penta
open Penta.Bridge (epoch dist)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)

def Common (x y : Row) := ∀i≤(5525:Int),x i=y i
def station (x : Row) := view (run x 7163) (-1862)
def reversed (x : Row) := view (run (veto x 2776 2749) 4387) (-1862)

theorem Common.cone (h : Common x y) (u : Nat) (j : Int) (l : j+↑u≤5525) :
    run x u j=run y u j := by
  apply light_cone
  intro i _ q
  exact h i (by omega)

theorem Common.flip (h : Common x y) (j : Int) (l : j≤site true) :
    reversed x j=reversed y j := by
  rw [show site true=224 by rfl] at l
  rw [reversed,reversed,view,view]
  apply light_cone
  intro i _ q
  rw [veto,veto,h.cone _ _ (by omega)]

theorem Common.ordinary (h : Common x y) (j : Int) (l : j≤site true) :
    station x j=station y j := by
  rw [show site true=224 by rfl] at l
  rw [station,station,view,view,h.cone 7163 (-1862+j) (by omega)]

theorem preserve {w : Program} (h : Common x (board w b)) (i : Fin 3) :
    run x (epoch b i.val) (Penta.Bridge.site b i.val)=
      (Penta.Bridge.tape b i.val).head?.getD false := by
  have hi : -27≤Penta.Bridge.site b i.val-↑(epoch b i.val) ∧
      Penta.Bridge.site b i.val+↑(epoch b i.val)≤5525 := by
    exact (by decide +kernel : ∀b,∀i : Fin 3,
      -27≤Penta.Bridge.site b i.val-↑(epoch b i.val) ∧
      Penta.Bridge.site b i.val+↑(epoch b i.val)≤5525) b i
  rw [h.cone _ _ hi.2,region _ _ _ _ (by omega),Penta.Bridge.keep _ _ _ hi.1,
    Penta.Bridge.sample]

theorem external {g : Bool → Bool → Bool} (h : Common x (board (dispatch g) b)) :
    run x 2776 2749=b ∧ Admit g (station x) b ∧ Admit g (reversed x) (!b) := by
  have e := execute g b
  refine ⟨(h.cone 2776 2749 (by decide)).trans (generated _ _),?_,?_⟩
  · exact enter (fresh e.1.1 (fun j l=>h.ordinary j (Int.le_of_lt l)))
      ((h.ordinary _ (Int.le_refl _)).trans e.1.2.1)
  exact enter (fresh e.2.1 (fun j l=>h.flip j (Int.le_of_lt l)))
    ((h.flip _ (Int.le_refl _)).trans e.2.2.1)

def aux (w : Program) (b e : Bool) : Row := fun i => if i=5696 then e else board w b i

theorem auxiliary (w : Program) (b e : Bool) :
    Common (aux w b e) (board w b) ∧ aux w b e 5696=e ∧
      ∀i,i≠5696 → aux w b e i=board w b i :=
  ⟨fun i l=>if_neg (by omega),if_pos rfl,fun _ l=>if_neg l⟩

theorem combine (g : Bool → Bool → Bool) (b e : Bool) :
    let x := aux (dispatch g) b e
    Admit g (station x) b ∧ Admit g (reversed x) (!b) :=
  (external (auxiliary _ _ _).1).2

end Pilot
end Rule30.TrackChime.Switchback.Fork.Jump
