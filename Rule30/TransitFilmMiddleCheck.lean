import Rule30.TransitFilmMiddle

/-!
Initial strips for the finite middle interval. The Ring check can
use a finite two-cell pulse in place of the alternating exterior.
The agreement proof below is only on the nonpositive coordinates.
-/
namespace Rule30.Transit.Film
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Plan.Packed (ones)
open Packet (Has)
set_option maxRecDepth 60000
set_option maxHeartbeats 15000000

theorem fitOnes {x : Row} {L W T h : Nat}
    (e : ∀ j, x j=decide (0≤j ∧ j<(h:Int))) :
    (Middle.mk L W T (ones h <<< L)).Fits x := by
  intro t i _
  have v : Has x (-↑L) (i+1+2*t) (ones h <<< L) := by
    intro j _
    rw [Nat.testBit_shiftLeft,Plan.Packed.ones_bit,e,
      Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
    omega
  exact (v.after (m:=i+1) t (Nat.le_refl _) i (by omega)).trans
    (by rw [frame,show -(L:Int)+t+i=↑i-L+↑t by omega])

namespace Binary
open Drift.Binary (off)
open Queue.Alarm (seed seed_bit)

def mid : Middle := ⟨5025,5006,15,15<<<5025⟩
def family := [449,3393,2497,3521,26945,18881]

theorem initial : mid.Fits seed := by
  apply fitOnes (h:=4)
  intro j
  rw [seed_bit,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];omega

private theorem verifiedMiddle : ∀ u a b : Bool, mid.reached ⟨u,a,b⟩ family 15=0 := by
  decide +kernel

theorem middle (m : Mark) {r : Nat → Int} (p : Drift.Inside r)
    (l : -4993<r 0) (h : r 0< -19) : m.seen r off := by
  have e (s : Nat) (a : s∈family) : Quiet seed off s := by
    apply quiet
    simp [family] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have z : mid.T=15 ∧ mid.L=5025 ∧ mid.W=5006 := by decide
  exact Middle.crossing p.walk initial (by omega) (verifiedMiddle m.later m.a m.b) e
    (by omega) (by omega)

end Binary

namespace Hex
open Drift.Hex (off)
open HeadPilot (flat)

def two : Row := fun j => decide (0≤j ∧ j<2)

theorem replace (t : Nat) (j : Int) (l : j≤0) : frame two t j=frame flat t j := by
  have one (s : Nat) : frame two s 1=true :=
    (Pulse.dark (x:=two) (j:=1) (by intro i v;rw [two,decide_eq_false (by omega)]) s).1
  have pair (s : Nat) : (frame flat s 0 || frame flat s 1)=true := by
    rw [HeadPilot.alternating _ _ (by decide),HeadPilot.alternating _ _ (by decide),
      Bool.or_eq_true,decide_eq_true_iff,decide_eq_true_iff];omega
  induction t generalizing j with
  | zero =>
    rw [Ruler.origin,Ruler.origin,two,flat,Bool.eq_iff_iff,decide_eq_true_iff,
      decide_eq_true_iff];omega
  | succ t ih =>
    rw [HeadPilot.tick,HeadPilot.tick,ih _ l]
    by_cases u : j=0
    · rw [u,show (0:Int)+1=1 by decide,localRule,localRule,one,
        HeadPilot.alternating _ _ (by decide),HeadPilot.alternating _ _ (by decide)]
      have p : (decide (((1:Int)+↑t)%2=0) || frame flat t (0+2))=true := by
        rw [HeadPilot.alternating _ _ (by decide),Bool.or_eq_true,decide_eq_true_iff,
          decide_eq_true_iff];omega
      rw [p,Bool.true_or]
    by_cases v : j= -1
    · rw [v,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,localRule,
        localRule,one,pair,Bool.or_true]
    rw [ih _ (by omega),ih _ (by omega)]

def mid : Middle := ⟨13085,13069,45,3<<<13085⟩
def family := [417,6497,6561,103841,104673]

theorem initial : mid.Fits flat := by
  have e : mid.Fits two := fitOnes (h:=2) (fun _ => rfl)
  intro t i b
  rw [e _ _ b,replace _ _ (by omega)]

private theorem verifiedMiddle : ∀ u a b : Bool, mid.reached ⟨u,a,b⟩ family 45=0 := by
  decide +kernel

theorem middle (m : Mark) {r : Nat → Int} (p : Drift.Inside r)
    (l : -12993<r 0) (h : r 0< -16) : m.seen r off := by
  have e (s : Nat) (a : s∈family) : Quiet flat off s := by
    apply quiet
    simp [family] at a
    rcases a with rfl|rfl|rfl|rfl|rfl <;> decide
  have z : mid.T=45 ∧ mid.L=13085 ∧ mid.W=13069 := by decide
  exact Middle.crossing p.walk initial (by omega) (verifiedMiddle m.later m.a m.b) e
    (by omega) (by omega)

end Hex
end Rule30.Transit.Film
