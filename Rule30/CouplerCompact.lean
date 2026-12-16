import Rule30.CouplerWicketVeto
import Rule30.Locality

/-! Arbitrarily long survival, finite patches and infinite
continuations of the phase-two latch. -/
namespace Rule30.Coupler.Wicket.Compact
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {a : Int} {k m n : Nat} {x y z : Row}

def Same (a : Int) (n : Nat) (x y : Row) := ∀i<a+↑n,x i=y i
def Survives (x : Row) (a : Int) (k : Nat) := Ready x a ∧ ∀j<k,¬Low x a j
def Unbounded (a : Int) := ∀k,∃x,Survives x a k
def Forever (a : Int) := ∃x,Ready x a ∧ ∀j,¬Low x a j
def width (k : Nat) := max 7 (11*k+4)

theorem literal (g : Same a n x y) (h : m≤n) : word x a m=word y a m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases p : j<m
  · rw [word_bit _ _ p,word_bit _ _ p];exact g _ (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem transfer (g : Same a n x y) (h : 7≤n) (w : Ready x a) : Ready y a := by
  have f : fire x a ↔ fire y a := by
    rw [fire,fire,literal g (show 4≤n by omega),g (a+4) (by omega),
      g (a+5) (by omega),g (a+6) (by omega)]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i l
    rw [←g i (by omega),w.1.1 i l]
  · rw [←literal g (show 4≤n by omega)];exact w.1.2
  · rw [←f,←g (a+3) (by omega)];exact w.2.1
  rw [←f,←literal g (show 6≤n by omega)]
  exact w.2.2

theorem limit (h : Survives x a k) (g : Same a (width k) x y) : Survives y a k := by
  refine ⟨transfer g (by unfold width;omega) h.1,?_⟩
  intro j l u
  apply h.2 j l
  rw [Low,light_cone (y:=y) (fun i _ p => g i (by unfold width;omega))]
  exact u

def trim (x : Row) (a : Int) (n : Nat) : Row := fun i => if i<a+↑n then x i else false

theorem patched (h : Survives x a k) :
    ∃y,Survives y a k ∧ ∀i,a+↑(width k)≤i → y i=false := by
  exact ⟨trim x a (width k),limit h (fun i l => by rw [trim,if_pos l]),
    fun i l => by rw [trim,if_neg (by omega)]⟩

end Rule30.Coupler.Wicket.Compact
