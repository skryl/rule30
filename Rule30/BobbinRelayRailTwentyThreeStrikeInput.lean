import Rule30.BobbinRelayRailTwentyThreeStrikeFire
import Rule30.BobbinRelayRailTwentyThreeStrikeClock

/-! Activation depends only on the operands strictly before the addressed bit. All later bits and that operand can change without changing the incoming command sequence. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {a b : Data} {i k t : Nat}

theorem sameEast (h : ∀j<i,a j=b j) (z : Int) (l : pin i<z) :
    idle a z=idle b z := by
  rw [idle,idle,board,board]
  by_cases d : 0≤z
  · rw [if_pos d,if_pos d]
  rw [if_neg d,if_neg d]
  dsimp only
  by_cases e : ((0:Int)-1-z).toNat/372<i
  · rw [h _ e]
  have f : ((0:Int)-1-z).toNat%372<4 := by unfold pin at l;omega
  have u : ∀x y : Bool,∀d : Fin 4,(tile x).testBit d.val=(tile y).testBit d.val :=
    by decide +kernel
  exact u _ _ ⟨_,f⟩

theorem activated (k : Nat) (h : ∀j<i,a j=b j) (z : Int) (l : pin i<z) :
    active k a z=active k b z := by
  rw [active,active,Reset.patch,Reset.patch]
  split
  · rfl
  exact sameEast h z l

theorem independent {x y : Row} (t : Nat) (e : ∀z,pin i<z → x z=y z) :
    command (sample x i t)=command (sample y i t) := by
  have g := Ruler.same (a:=pin i+1) (fun z l => e z (by omega)) t
  rw [command,command,sample,sample,g _ (by omega),g _ (by omega)]
  rfl

theorem intact.change (h : ∀j<i,a j=b j) :
    intact (active k a) a i t ↔ intact (active k b) b i t := by
  rw [intact,intact,independent t (activated k h),independent t (sameEast h)]

theorem Contact.change (q : Contact (active k a) a i t) (h : ∀j<i,a j=b j) :
    Contact (active k b) b i t :=
  ⟨fun f => q.changed ((intact.change h).mpr f),
   fun u l => (intact.change h).mp (q.before u l)⟩

theorem Contact.flip (q : Contact (active k a) a i t) (h : ∀j<i,a j=b j)
    (flip : b i= !a i) :
    sample (active k b) i t 0= !sample (active k a) i t 0 := by
  rw [((q.change h).fresh (same k b)) 0 (by decide),(q.fresh (same k a)) 0 (by decide),
    nominal _ _ _ 0 (by decide) (by decide),nominal _ _ _ 0 (by decide) (by decide),
    Watch.state,Watch.state,flip,(primary _ _).1,(primary (phase (a i) _) _).1]
  exact (show ∀u v w : Bool, (((!u) ^^ v) ^^ w)= !((u ^^ v) ^^ w) by decide) _ _ _

theorem boundaries (k : Nat) (s : List Bool) :
    (∀z : Int,z< -372*(s.length:Int) → active k (store s) z=idle (fun _ => false) z) ∧
    (∀z≥Reset.east k,active k (store s) z=idle (fun _ => false) z) := by
  constructor
  · intro z l
    exact (same k (store s) z (by omega)).trans ((ArrayBit.finite 0 s).2 z (by omega)).1
  intro z l
  rw [active,Reset.outside k _ _ (by decide) z (by unfold Reset.east at l;omega),
    idle,board,board,if_pos (by unfold Reset.east at l;omega),if_pos (by unfold Reset.east at l;omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
