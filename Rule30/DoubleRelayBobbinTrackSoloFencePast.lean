import Rule30.DoubleRelayBobbinTrackSoloFencePatch

/-! The western control can be computed from the two moving boundary traces strictly before launch. The actual launch value never enters this calculation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Wire


def Past (u k : Nat) := Fin (u+k) → Bool × Bool

def pins (u k : Nat) (x : Row) : Past u k :=
  fun t => (Ruler.frame x t.val (11-↑u), Ruler.frame x t.val (11-↑u+1))

/-- Evolve just the lower side. The boundary supplies a pair of cells
at each strict prelaunch date. Newly computed boundary cells are ignored. -/
def lower (u k : Nat) (p : Past u k) (x : Row) : Nat → Row
  | 0 => x
  | t+1 =>
    let y := lower u k p x t
    Ruler.frame (fun i => if l : t<u+k then
      if i=11-↑u then (p ⟨t,l⟩).1 else if i=11-↑u+1 then (p ⟨t,l⟩).2 else y i
      else y i) 1

variable {x y : Row} {u k d : Nat} {p : Past u k}

theorem lower_eq (e : pins u k x=p) (t : Nat) (l : t≤u+k)
    (i : Int) (b : i<11-(u:Int)) : lower u k p x t i=Ruler.frame x t i := by
  subst p
  induction t generalizing i with
  | zero => rw [lower,Ruler.origin]
  | succ t ih =>
    let y := lower u k (pins u k x) x t
    have a (j : Int) (h : j<11-↑u+2) :
        (if g : t<u+k then if j=11-↑u then (pins u k x ⟨t,g⟩).1
          else if j=11-↑u+1 then (pins u k x ⟨t,g⟩).2 else y j else y j)=Ruler.frame x t j := by
      rw [dif_pos (by omega)]
      split
      · next e => rw [e];rfl
      split
      · next e => rw [e];rfl
      exact ih (by omega) _ (by omega)
    rw [lower,Ruler.add]
    exact light_cone (fun _ _ r => a _ (by omega))

theorem lower_same (e : ∀i<11-(u:Int),x i=y i) (t : Nat)
    (i : Int) (b : i<11-(u:Int)) (l : t≤u+k) : lower u k p x t i=lower u k p y t i := by
  induction t generalizing i with
  | zero => exact e i b
  | succ t ih =>
    rw [lower,lower]
    apply light_cone
    intro j _ r
    dsimp only
    rw [dif_pos (by omega),dif_pos (by omega)]
    split
    · rfl
    split
    · rfl
    exact ih _ (by omega) (by omega)

/-- One extra tick of coverage comes from the forced high absorbing
the unknown neighbor when computing the low pair. -/
theorem covered (e : ∀i<11-(u:Int),x i=y i) {n : Nat} {i : Int}
    (l : 0<n) (r : i+2*↑n≤11-↑u+1) :
    Ruler.frame (set x (11-↑u) true) n i=Ruler.frame (set y (11-↑u) true) n i := by
  have a (j : Int) (v : j<11-↑u) : Ruler.frame (set x (11-↑u) true) 1 j =
      Ruler.frame (set y (11-↑u) true) 1 j := by
    have b (w : Int) (h : w≤11-↑u) : set x (11-↑u) true w=set y (11-↑u) true w := by
      rw [set,set]
      split
      · rfl
      rw [e _ (by omega)]
    simp only [Ruler.frame,run,Rule30.step]
    simp only [Int.natCast_one,run,b _ (by omega : j+1-1≤11-↑u),b _ (by omega : j+1≤11-↑u)]
    by_cases g : j+1=11-↑u
    · rw [g,set_here];simp [localRule]
    rw [b _ (by omega)]
  rw [show n=1+(n-1) by omega,Ruler.add,Ruler.add]
  exact light_cone (fun _ _ h => a _ (by omega))

end Wire

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
