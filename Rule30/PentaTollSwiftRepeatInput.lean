import Rule30.PacketLightRay
import Rule30.PentaTollSwiftPeriod

/-! A finite eastern patch, followed by the all-zero tail, gives
the raw preload bits. Their light rays reach the fixed admission site
220 at tick 139074j−344. Propagation on those rays is not assumed. -/
namespace Rule30.Penta.Toll.Swift.Port
open Diagonal.Packets (Ray)
set_option Elab.async false
set_option maxHeartbeats 2500000

def path : Ray := ⟨2,fun j => 69534*j-63⟩
def sample (x : Row) : Nat → Bool
  | 0 => false
  | j+1 => path.read x (j+1)

theorem readAt (x : Row) (j : Nat) (l : 0<j) :
    sample x j=run x (69534*j-63) (69540*(j:Int)-61) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [sample,Ray.read,Diagonal.Packets.Ground.right,Ray.edge,path]
    dsimp only
    apply congrArg (run x (69534*(j+1)-63))
    omega

theorem ray (j : Nat) (l : 0<j) :
    (69540*(j:Int)-61)-220=↑((139074*j-344)-(69534*j-63):Nat) ∧
    (69540*(j:Int)-61)-↑(69534*j-63:Nat)=8+6*↑(j-1:Nat) := by omega

def zeros : Period := ⟨[false],by decide⟩
def fill (v : Nat → Bool) (n : Nat) := path.write (fun _ => false) v 1 n
def patch (v : Nat → Bool) (n : Nat) :=
  List.ofFn (fun i : Fin (6*n) => fill v n (8+i.val))

theorem size (v : Nat → Bool) (n : Nat) : (patch v n).length=6*n := List.length_ofFn

theorem data (p : Program) (d : Nat) (v : Nat → Bool) (n : Nat)
    (i : Int) (l : 8≤i) : (input p d zeros).row (patch v n) i=fill v n i := by
  let j := (i-8).toNat
  have e : i=8+↑j := by unfold j;omega
  have b := eastBit p d zeros (patch v n) j
  rw [←e] at b
  rw [b]
  simp only [patch,List.length_ofFn,List.getElem_ofFn]
  split
  · rw [e]
  rw [fill,path.outside _ _ _ _ _ (.inr (by simp only [Ray.edge,path];omega))]
  simp [zeros,Period.read]

theorem loaded (p : Program) (d : Nat) (v : Nat → Bool) (n : Nat)
    (lo : v 0=false) (hi : ∀i,n<i → v i=false) :
    sample ((input p d zeros).row (patch v n))=v := by
  funext j
  cases j with
  | zero => rw [lo,sample]
  | succ j =>
    rw [sample,path.agree _ (y:=fill v n) (fun i l => data _ _ _ _ i
      (by simp only [Ray.edge,path] at l;omega))]
    exact path.inputs _ _ _ _ _ (by omega) (fun _ _ => rfl) (fun i l => hi i (by omega))

end Rule30.Penta.Toll.Swift.Port
