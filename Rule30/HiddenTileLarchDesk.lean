import Rule30.HiddenTileLarchPort

/-! Mark exactly when the two jack sites are both low. The
complete singleton aperture fits in a finite western plate. -/
namespace Rule30.HiddenTile.Larch
open Difference.Pivot.Port (Card)
open Fir (view)
open Oak (front)
open Yew (panel blank)

def card : Card := ⟨true,false⟩
def desk := panel card blank
def size := 16629
def plate (x : Row) (w : Nat) := ∀i,-↑w≤i → i< -1 → x i=desk i
def Test (x : Row) (b : Bool) :=
  Spruce.Window (Oak.window x) b ∧ (Cedar.occupied (Oak.window x) ↔ b=true)

variable {x : Row} {w : Nat}

theorem select (b : Bool) : card.use b=(!b) := by cases b <;> rfl

private theorem complete (h : ∀i< -1,x i=desk i) :
    Spruce.Window (Oak.window x) (!(jack x)) := by
  have g : Port x card (view (Cedar.prepare 0 false (view blank 8688)) 7) := h
  have a := g.use
  have v : Cedar.Entry (front x) 0 (card.use (jack x)) false (view blank 8688) := by
    refine ⟨a.1,?_⟩
    intro i l
    rw [front,view,a.2 _ (by omega),view,show (7:Int)+(-7+i)=i by omega]
  have z := v.ready.window
  rw [Bool.xor_false,select] at z
  exact z

theorem plate.output (g : plate x w) (l : size≤w) : Test x (!(jack x)) := by
  let y : Row := fun i => if i< -1 then desk i else x i
  have a := complete (x:=y) (fun _ h => if_pos h)
  have e : jack y=jack x := by simp [jack,y]
  rw [e] at a
  have b : Spruce.Window (Oak.window x) (!(jack x)) := by
    intro i h
    rw [←a _ h,Oak.window,Oak.window,Ash.tape,Ash.tape,Elm.arrive,Elm.arrive,
      view,view,view,view]
    apply light_cone
    intro j h _
    unfold y
    split
    · exact g j (by unfold size at *;omega) (by assumption)
    rfl
  exact ⟨b,(Cedar.transcript b 0).2.2.2.2.2⟩

end Rule30.HiddenTile.Larch
