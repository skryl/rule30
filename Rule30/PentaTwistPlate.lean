import Rule30.PentaTwistAlarm
import Rule30.PentaTwistHead

/-! Two independent masks on a 116-cell launcher. When the inputs
agree the entire strip keeps a 17-tick moving clock. Both other
cases emit the same certified seam at tick 68. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile
open HiddenTile.Balance (launch)
open HiddenTile.Balance.Socket (panel Sends)
open Ruler (frame)
set_option Elab.async false

def initial := 0x71b9e2118c3884f7b294351ca53f4
def first := 0x180000000000000000000
def second := 0xadc00000000000000000000
def patch (x y : Bool) := initial ^^^ (if x then first else 0) ^^^ (if y then second else 0)

theorem independent : first &&& second=0 := by decide +kernel

def carrier (x y : Bool) : Row := fun i =>
  if i<116 then (patch x y).testBit i.toNat else lane false 0 (i-116)

def film (x y : Bool) : Nat → Nat
  | 0 => patch x y
  | t+1 => tick (2^116*(clock false t%4)+film x y t)%2^116

theorem fits (x y : Bool) (t : Nat) : film x y t<2^116 := by
  cases t
  case zero => cases x <;> cases y <;> decide +kernel
  rw [film]
  exact Nat.mod_lt _ (by decide)

theorem clocked (x y : Bool) (t : Nat) (i : Int) (h : 116≤i) :
    Ruler.frame (carrier x y) t i=lane false t (i-116) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,carrier,if_neg (by omega)]
  | succ t ih =>
    rw [HiddenTile.advance,ih i h,ih _ (by omega),ih _ (by omega),lane_next,
      show i+1-116=i-116+1 by omega,show i+2-116=i-116+2 by omega]

theorem strip (x y : Bool) (t : Nat) :
    Strip (Ruler.frame (carrier x y) t) 0 116 (film x y t) := by
  induction t with
  | zero =>
    intro i hi
    rw [Ruler.origin,carrier,if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
    rfl
  | succ t ih =>
    have s : Strip (Ruler.frame (carrier x y) t) 116 2 (clock false t%4) := by
      intro i hi
      rw [clocked _ _ _ _ (by omega),lane,show (((116:Int)+↑i-116)%26).toNat=i by omega]
      change _=Nat.testBit (clock false t%2^2) i
      rw [Nat.testBit_mod_two_pow];simp [hi]
    have z : Strip (Ruler.frame (carrier x y) t) (116-↑(116:Nat)) 116 (film x y t) := by
      rw [show (116:Int)-↑(116:Nat)=0 by decide];exact ih
    have g := (Pace.join z s (fits x y t)).next
    rw [show (116:Int)-↑(116:Nat)=0 by decide] at g
    exact g.trim (by decide) rfl

theorem periodic (x : Bool) (t : Nat) : film x x (t+17)=film x x t := by
  induction t with
  | zero => cases x <;> decide +kernel
  | succ t ih =>
    rw [show t+1+17=t+17+1 by omega,film,ih,film,clock,clock,
      show (t+17)%17=t%17 by omega]

theorem periodicMod (x : Bool) (t : Nat) : film x x t=film x x (t%17) := by
  by_cases h : t<17
  · rw [Nat.mod_eq_of_lt h]
  have p := periodic x (t-17)
  rw [show t-17+17=t by omega] at p
  rw [p,periodicMod x (t-17),show (t-17)%17=t%17 by omega]
termination_by t
decreasing_by omega

set_option maxHeartbeats 4000000 in
theorem safe : ∀ x y : Bool, ∀ t : Fin 68, film x y t.val%4=clock false t.val%4 :=
  by decide +kernel

theorem launchCheck : ∀ x y : Bool, (x ^^ y)=true →
    2<Pace.seam.count ∧ Pace.seam.width 2≤116 ∧
    film x y 68 % 2^(Pace.seam.width 2)=Pace.seam.value 2 := by decide +kernel

theorem sends (x y : Bool) : Sends (carrier x y) (x ^^ y) := by
  constructor
  · intro t l
    apply (strip _ _ _).trim (by decide)
    rcases l with a|a
    · exact safe x y ⟨t,a⟩
    have h : x=y := by cases x <;> cases y <;> first | rfl | contradiction
    subst y
    rw [periodicMod,←clock_mod false t]
    exact safe x x ⟨t%17,by omega⟩
  intro g
  obtain ⟨d,e,f⟩ := launchCheck _ _ g
  exact ⟨2,d,(strip _ _ _).trim e f⟩

end Rule30.Penta.Slant.Twist
