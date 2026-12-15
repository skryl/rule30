import Rule30.ForwardLoomWeaveCold
import Rule30.ForwardLoomWeaveLaunchZero
import Rule30.ForwardLoomWeaveLaunchOne

/-!
A common lower row up through offset 956 accepts the literal next
cell as the signal bit, with no restriction on any higher cell.
-/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)

def port : Bool → Page
  | false => LaunchZero.state0
  | true => LaunchOne.state0

def outlet : Bool → Page
  | false => LaunchZero.state699
  | true => LaunchOne.state725

theorem run_port (s : Bool) : Path 17 (wait s) (port s) (outlet s) := by
  cases s
  · exact LaunchZero.certified
  · exact LaunchOne.certified

theorem port_bits (s : Bool) :
    0<(port s).count ∧ (port s).width 0=958 ∧
    (port s).value 0=marker s ∧ (outlet s).count=1 ∧
    (outlet s).width 0=34 ∧ (outlet s).value 0=tip s ∧
    (17+wait s)%34=phase s%34 := by
  cases s <;> decide +kernel

def Loaded (x : Row) (j : Int) (bs : List Block) :=
  Cold x j 17 bs ∧ Strip x j 957 pad

variable {x : Row} {j : Int} {s : Bool} {bs : List Block}

set_option exponentiation.threshold 2048 in
theorem add_pin (a : Strip x j 957 pad) (v : x (j+957)=s) :
    Strip x j 958 (marker s) := by
  have l : pad<2^957 := by decide +kernel
  intro i hi
  by_cases w : i<957
  · rw [a i w,marker,Nat.mul_comm,Nat.testBit_two_pow_mul_add _ l,if_pos w]
  rw [show i=957 by omega]
  exact v.trans
    (show s=(marker s).testBit 957 by cases s <;> decide +kernel)

theorem Loaded.entry (h : Loaded x j bs) (v : x (j+957)=s) : (port s).On x j := by
  obtain ⟨l,u,w,_⟩ := port_bits s
  refine ⟨0,l,?_⟩
  rw [u,w]
  exact add_pin h.2 v

theorem Loaded.launch (h : Loaded x j bs) (v : x (j+957)=s) :
    Hot (frame x (wait s)) j s bs := by
  obtain ⟨f,i,u,w⟩ := run_port s (h.entry v)
  obtain ⟨_,_,_,l,a,d,g⟩ := port_bits s
  rw [l] at u
  rw [show i=0 by omega,a,d] at w
  exact ⟨(h.1.wait f).adjust g,w⟩

theorem Loaded.before (h : Loaded x j bs) (v : x (j+957)=s) {t : Nat} (u : t<wait s) :
    Strip (frame x t) (j-↑(width bs)) 2 (pair (17+offset bs+t)) := by
  have a := (run_port s (h.entry v)).1
  rw [show 17+offset bs+t=17+t+offset bs by omega]
  exact (h.1.wait (t:=t) fun r hr => a r (by omega)).last (a t u)

end Rule30.ForwardLoom.Weave
