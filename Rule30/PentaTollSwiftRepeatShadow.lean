import Rule30.PacketLightRayLast
import Rule30.PentaTollSwiftRepeatInput

/-! The last high of this particular finite preload cannot be
communicated by copying the sample along its fastest west-going
ray. At the sample tick its western neighbor masks it. This is
a statement about one path and a diagnostic edit, not a prohibition
on an earlier transmission or on decoding the initial patch. -/
namespace Rule30.Penta.Toll.Swift.Port
open Diagonal.Packets (Ray)
set_option Elab.async false
set_option maxHeartbeats 2500000

variable (p : Program) (d : Nat) (v : Nat → Bool) (n j : Nat)

def entered := (input p d zeros).row (patch v n)

theorem lastNeighbor (lo : 1<j) (hi : j≤n)
    (on : v j=true) (lastHigh : ∀i,j<i → v i=false) :
    run (entered p d v n) (69534*j-63) (69540*(j:Int)-61-1)=true := by
  have g := path.final v 1 n j (by omega) (by omega) on lastHigh
  have a : 8≤path.edge j-1 := by simp only [Ray.edge,path];omega
  have eq (i : Int) (l : path.edge j-1≤i) : entered p d v n i=fill v n i :=
    data p d v n i (by omega)
  have b : entered p d v n (path.edge j)=true :=
    (eq _ (by omega)).trans g.1
  have c : ∀m>path.edge j,entered p d v n m=false :=
    fun m l => (eq m (by omega)).trans (g.2.1 m l)
  have z : entered p d v n (path.edge j-1)=false :=
    (eq _ (by omega)).trans g.2.2
  have w := Ray.adjacent b c z (69534*j-63)
  rw [show (69534*j-63)%2=1 by omega,decide_eq_true (by decide : 1=1)] at w
  rw [show 69540*(j:Int)-61-1=path.edge j+↑(69534*j-63:Nat)-1
      by simp only [Ray.edge,path];omega]
  exact w

/-- No choice of replacement for the current sample or its entire
eastern half can change the destination at this earliest arrival. -/
theorem lastMasked (lo : 1<j) (hi : j≤n)
    (on : v j=true) (lastHigh : ∀i,j<i → v i=false)
    (y : Row) (same : ∀i<69540*(j:Int)-61,run (entered p d v n) (69534*j-63) i=y i) :
    run (entered p d v n) (139074*j-344) 220=
    run y ((139074*j-344)-(69534*j-63)) 220 := by
  have h := Ray.stopped same (lastNeighbor p d v n j lo hi on lastHigh)
    ((139074*j-344)-(69534*j-63)) (by omega)
  rw [←run_add,show 69534*j-63+(139074*j-344-(69534*j-63))=139074*j-344 by omega,
      show 69540*(j:Int)-61-↑(139074*j-344-(69534*j-63):Nat)=220 by omega] at h
  exact h

end Rule30.Penta.Toll.Swift.Port
