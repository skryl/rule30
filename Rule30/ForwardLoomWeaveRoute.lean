import Rule30.ForwardLoomWeaveTrace
import Rule30.ForwardLoomWeavePin

/-! The exact crossing times and early exclusions start from the
same cold field and the value of one cell of the running system. -/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)

def duration (bs : List Block) (s : Bool) := wait s+time bs s

variable {x : Row} {j : Int} {s : Bool} {as bs : List Block}

theorem alignment (bs : List Block) (s : Bool) :
    (17+offset bs+duration bs s)%34=phase (state bs s)%34 := by
  have := phase_time bs s
  have := (port_bits s).2.2.2.2.2.2
  unfold duration
  omega

theorem Loaded.cross (h : Loaded x j (as++bs)) (v : x (j+957)=s) :
    Hot (frame x (duration as s)) (j-↑(width as)) (state as s) bs := by
  rw [duration,Ruler.add]
  exact (h.launch v).cross

theorem Loaded.arrive (h : Loaded x j bs) (v : x (j+957)=s) :
    pulse (frame x (duration bs s)) (j-↑(width bs)) (state bs s) := by
  rw [duration,Ruler.add]
  exact (h.launch v).arrive

theorem Loaded.idle (h : Loaded x j bs) (v : x (j+957)=s)
    {t : Nat} (u : t<duration bs s) :
    Strip (frame x t) (j-↑(width bs)) 2 (pair (17+offset bs+t)) := by
  by_cases e : t<wait s
  · exact h.before v e
  rw [duration] at u
  have a := (h.launch v).idle (t:=t-wait s) (by omega)
  have := (port_bits s).2.2.2.2.2.2
  rw [←Ruler.add,show wait s+(t-wait s)=t by omega,pair,
    show (phase s+offset bs+(t-wait s))%34=(17+offset bs+t)%34 by omega] at a
  exact a

theorem Loaded.first (h : Loaded x j bs) (v : x (j+957)=s) :
    (∀ t, t<duration bs s →
      frame x t (j-↑(width bs))=(pair (17+offset bs+t)).testBit 0) ∧
    frame x (duration bs s) (j-↑(width bs))=false ∧
    (pair (17+offset bs+duration bs s)).testBit 0=true := by
  refine ⟨fun t ht => ?_,?_,?_⟩
  · simpa only [Int.natCast_zero,Int.add_zero] using h.idle v ht 0 (by decide)
  · simpa only [Int.natCast_zero,Int.add_zero] using
      (h.arrive v 0 (by decide)).trans (live _).1
  · rw [pair,alignment]
    exact (live _).2

end Rule30.ForwardLoom.Weave
