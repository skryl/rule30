import Rule30.TrackSpoolDuoPathRun

/-! Every site read by the observer is in the moving strip.
The observer therefore also works on orbits that have been
intervened on outside this cone. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 500000

def Agree (y w : Row) (j : Nat) (d : Int) :=
  ∀i,d+↑j<i → y i=w i

namespace Agree

variable {α : Type} {a : Alphabet α} {r i k j m : Nat} {z d : Int}
    {q : Quad.Q} {y w : Row} {b : Bool} {v : Word} {f : Table α}

theorem tapAt (e : Agree y w j (Duo.next a r z)) (l : k<a.B/2) (h : i<r) :
    tap y j z r k q i b=tap w j z r k q i b := by
  have g := Nat.mul_le_mul_left (304*r) l
  rw [Nat.mul_succ] at g
  have u : Quad.shift q true < 4 := Nat.mod_lt _ (by decide)
  unfold tap
  apply e
  simp only [Duo.next,width,point,locate,Quad.unitAt,Quad.pairAt]
  split <;> omega

theorem packetAt (e : Agree y w j (Duo.next a r z)) (l : k<a.B/2) (h : v.length<r)
    (q : Quad.Q) : packet y j z r k q v=packet w j z r k q v := by
  dsimp only [packet]
  rw [tapAt e l (by omega : 0<r)]
  split
  · apply congrArg List.ofFn
    funext i
    exact tapAt e l (by omega)
  rfl

theorem readAt (e : Agree y w j (Duo.next a r z)) (h : Fits f r) :
    Duo.read a r y j z f=Duo.read a r w j z f := by
  unfold Duo.read
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i h'
  have l := List.mem_range.mp h'
  simp only [group,packetAt e l (h _ _)]

theorem mono (e : Agree y w j d) {t : Int} (h : d≤t) : Agree y w j t :=
  fun i l => e i (by omega)

theorem displayAt (e : Agree y w j (Duo.finish a r z m)) (h : Fits f r) :
    display a r y j z f m=display a r w j z f m := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    have d : Duo.finish a r z (m+1)=Duo.finish a r (Duo.next a r z) m := by
      rw [Duo.finish,Duo.finish,Duo.next,Nat.mul_succ];omega
    rw [d] at e
    rw [display,display,readAt (e.mono (by unfold Duo.finish;omega)) h,ih e]

variable {n : Nat} {p : Program (Fin n)} {s : Fin n}

theorem stripAt (e : Agree y w j (z-↑(extent p s m))) (g : Bool) :
    Agree y w j (Duo.finish (Twin.symbols n) (radius p s) (atStrip p s g z m) m) := by
  apply e.mono
  cases g <;> simp only [Duo.finish,atStrip,secondAt,extent,Bool.false_eq_true,↓reduceIte] <;> omega

theorem sensorAt (e : Agree y w j (z-↑(extent p s m)))
    (l : k<m) (g : Bool) (v : Nat) (h : v<76) :
    y (seam p s g z m k-↑v+↑j)=w (seam p s g z m k-↑v+↑j) := by
  apply stripAt e g
  have a := Nat.mul_le_mul_left (Duo.width (Twin.symbols n) (radius p s)) l
  rw [Nat.mul_succ] at a
  have b : 76≤Duo.width (Twin.symbols n) (radius p s) := by unfold Duo.width;omega
  unfold seam Duo.finish
  omega

theorem controlsAt {y' w' : Row} (e : Agree y w j (z-↑(extent p s m)))
    (e' : Agree y' w' (j+1) (z-↑(extent p s m))) (l : k<m) :
    controls p s z m k j y y'=controls p s z m k j w w' := by
  unfold controls
  simp only [show (6:Int)=↑(6:Nat) from rfl,show (12:Int)=↑(12:Nat) from rfl,
    sensorAt e' l false 6 (by decide),sensorAt e l _ 12 (by decide)]

theorem screenAt {y' w' : Row} (e : Agree y w j (z-↑(extent p s m)))
    (e' : Agree y' w' (j+1) (z-↑(extent p s m))) (l : k<m) (i : Nat) :
    screen p s z m k i j y y'=screen p s z m k i j w w' := by
  simp only [screen,controlsAt e e' l]
  apply displayAt (stripAt e _)
  split
  · exact fits₀ _ _
  split
  · exact fits₁ _ _ _
  exact fits₂ _ _ _ _

end Agree

end Rule30.TrackSpool.Duo.Twins.Path
