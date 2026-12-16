import Rule30.CopperWarpReceiver

/-! Physical moving-clock laws on the same orbit, at every command. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
set_option maxRecDepth 4096
namespace Rig
variable (r : Rig)
def westCut : Int := -69 -104*↑r.span

theorem west : Base r.start r.westCut 47 := by
  intro i l
  unfold westCut at *
  rw [start,join,if_pos (by unfold ray;omega),
    ForwardLoom.Toggle.below _ _ (by omega),plain]
  apply same
  omega

theorem stable (i : Int) (l : r.origin≤i) :
    frame r.start (Seal.period r.p r.w) i=r.start i := by
  have z := RayPeriod.blank r.blank (Seal.radius r.p r.w) ((Seal.radius r.p r.w).log2+1)
    Nat.lt_log2_self 0 i (by unfold bound Seal.radius;omega)
  rw [Nat.zero_add,Ruler.origin] at z
  exact z

def runner : Clock where
  x := r.start
  d := r.origin
  P := Seal.period r.p r.w
  E := age 0 r.w
  H := r.stable
  B j := (r.origin-inspect r.westCut (2^(Seal.order r.p r.w+j))).toNat
  L j := by
    have := interior r.westCut (2^(Seal.order r.p r.w+j))
    have y := r.ordered
    have v : r.westCut ≤ 9 := by unfold westCut;omega
    rw [Seal.period,←Nat.pow_add,show r.origin-↑(r.origin-inspect r.westCut (2^(Seal.order r.p r.w+j))).toNat=
        inspect r.westCut (2^(Seal.order r.p r.w+j)) by omega]
    exact r.west.changed _

theorem loaded : Queue.Binary.Loaded r.runner r.p := by
  unfold Queue.Binary.Loaded Queue.Binary.table
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h g
  rw [List.getElem_ofFn]
  change r.start (r.origin+↑i)=_
  rw [r.literal _ (by omega),rail,show (r.origin+↑i-r.origin).toNat=i by omega,
    List.getElem?_append_left g,List.getElem?_eq_getElem g]
  rfl

def tape (x : Row) :=
  List.ofFn fun i : Fin r.w.length => x (r.origin+↑(raw r.p).length+↑i.val)

theorem input : r.tape r.start=r.w := by
  unfold tape
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h g
  rw [List.getElem_ofFn,r.literal _ (by omega),rail,
    show (r.origin+↑(raw r.p).length+↑i-r.origin).toNat=(raw r.p).length+i by omega,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem g]
  rfl

theorem calibration : r.runner.E=age 0 (r.tape r.start) := by rw [input];rfl

def visit (k : Nat) := Seal.period r.p r.w*elapsed r.p r.w k

theorem active (k : Nat) : r.runner.row (elapsed r.p r.w k)=frame r.start (r.visit k) := rfl

theorem parseAt (k : Nat) (l : live r.p r.w k) :
    let s := Queue.Flare.Focus.Path.state r.p r.w k
    Queue.Binary.State r.runner s (elapsed r.p r.w k) ∧
    (∀j v,parse r.runner (raw r.p).length (frame r.start (r.visit k)) j v=true ↔ k=j ∧ v=s.tape) := by
  obtain ⟨a,e,h⟩ := Queue.Binary.reaches (c:=r.runner) rfl l
  exact ⟨⟨k,a,e,h⟩,Queue.Binary.parsed _ e h⟩

theorem advance (k : Nat) (l : live r.p r.w (k+1)) :
    let s := Queue.Flare.Focus.Path.state r.p r.w k
    ∃ t,0<t ∧ (∀v,Queue.Binary.Move r.runner (shape r.p) (frame r.start (r.visit k)) v ↔ v=t) ∧
      r.visit k+Seal.period r.p r.w*t=r.visit (k+1) ∧
      Queue.Binary.State r.runner (CTS.next s) (elapsed r.p r.w (k+1)) := by
  obtain ⟨_,_,t,h,z,d,a⟩ := Queue.Binary.move r.loaded rfl l
  rw [d] at a
  refine ⟨t,h,z,?_,a⟩
  rw [visit,visit,←Nat.mul_add,d]

theorem rising (k i : Nat) (l : live r.p r.w k) (v : i<k) : r.visit i<r.visit k :=
  Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier r.loaded rfl l v) (Nat.two_pow_pos _)


end Rig

end Rule30.Copper.Warp
