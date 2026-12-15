import Rule30.CompassQueueFlareRunwayLiveResult
import Rule30.QuickLibrarySteerBack

/-! A backward extension with a blank eastern end. Its end first
reaches 78 precisely on the given Runway installation. In particular
the entire earlier detector window is zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
open Programs (layout)
open Quick.Seven.Library.Steer (wall base)
open Prefix (End)
open Pulse (Word)

def blank : Row := fun _ => false

def board (b : Bool) (s : Tape) (d : Nat) :=
  Quick.Seven.Library.Steer.Back.repair blank d 78 (layout b s)

theorem still (d : Nat) : run blank d=blank := by
  induction d with
  | zero => rfl
  | succ d ih => rw [run,ih];rfl

theorem edge (b : Bool) (s : Tape) : End (layout b s) 78 := by
  cases b
  · exact right s
  exact Live.right s

variable (b : Bool) (s : Tape) (d : Nat)

theorem vacant (i : Int) (h : i>78) : layout b s i=run blank d i := by
  rw [still]
  exact (edge b s).2 _ h

theorem restored : run (board b s d) d=layout b s :=
  (Quick.Seven.Library.Steer.Back.restore (vacant b s d)).1

theorem lower (i : Int) (h : i< -42*↑d) : board b s d i=wall (-25*↑d) i := by
  have p : ∀ i<0,layout b s i=wall 0 i := by
    intro j l
    cases b <;> simp [layout,start,Live.start,place,l,wall]
  simpa using Quick.Seven.Library.Steer.Back.lower (vacant b s d) p i (by omega)

theorem high (i : Int) (h : i>78-↑d) : board b s d i=false :=
  (Quick.Seven.Library.Steer.Back.restore (vacant b s d)).2 0 (by omega) i (by omega)

theorem endPoint : End (board b s d) (78-↑d) := by
  refine ⟨?_,high b s d⟩
  cases h : board b s d (78-↑d) with
  | true => rfl
  | false =>
    have e : ∀ i : Int,i≥78-↑d → board b s d i=blank i := by
      intro i l
      rcases show i=78-↑d ∨ i>78-↑d by omega with rfl|g
      · exact h
      exact high b s d _ g
    have u := Ruler.same e d _ (Int.le_refl _)
    rw [Ruler.frame,Ruler.frame,restored,still,Int.sub_add_cancel,(edge b s).1] at u
    contradiction

theorem atTime (u : Nat) : End (run (board b s d) u) (78-↑d+↑u) :=
  Edge.later (endPoint b s d) _

theorem entry (u : Nat) : End (run (board b s d) u) 78 ↔ u=d := by
  refine ⟨fun h => ?_,?_⟩
  · have z := h.unique (atTime b s d u)
    omega
  rintro rfl
  rw [restored]
  exact edge b s

theorem before (u : Nat) (l : u<d) : ¬alarm.fires (run (board b s d) u) := by
  intro g
  have y : run (board b s d) u 2578=true := g ⟨0,by decide⟩
  rw [(atTime b s d u).2 _ (by omega)] at y
  contradiction

def offset (d : Nat) : Int := -42*↑d-(((-42+25)*↑d)%137)

def width (d : Nat) := (79-↑d-offset d).toNat

theorem length (d : Nat) : 79+41*d≤width d ∧ width d≤215+41*d := by
  unfold width offset
  omega

def codeAt (b : Bool) (d : Nat) : Encoding where
  left := Anchor.code.left
  right := Anchor.code.right
  start _ := offset d
  data w := List.ofFn fun i : Fin (width d) => board b (take w) d (offset d+↑i.val)

theorem encoded (w : Word) : (codeAt b d).row w=board b (take w) d := by
  funext i
  rw [Encoding.row]
  simp only [codeAt,List.length_ofFn]
  split
  · rename_i h
    rw [lower _ _ _ _ (by unfold offset at h;omega)]
    simp only [Anchor.code,Period.read,List.get_eq_getElem,List.getElem_ofFn,
      List.length_ofFn,wall,base]
    congr 2
    unfold offset at h ⊢
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show offset d+↑(i-offset d).toNat=i by omega]
  rw [high _ _ _ _ (by unfold width at *;omega)]
  change (⟨[false],by decide⟩ : Period).read _=false
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
