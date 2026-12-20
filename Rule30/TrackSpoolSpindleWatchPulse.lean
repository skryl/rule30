import Rule30.TrackSpoolSpindleWatchStock

/-!
A Z byte from the complete accepted high lane with payload [1]
enters the Forward belt. All earlier gates and the terminal Hold
share the ordinary orbit with the receiver. The west of that Hold
is left free for the resident register.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Thread
open Ruler (frame)
open Rule30.Forward (Op)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500

def span (n : Nat) := 60+312*(n+2)

structure Sender (x : Row) (j : Int) (b : Bool) (w : Nat → Op) (n : Nat) : Prop where
  gate : Enter x j b
  chain : Belt x j (data w n) (n+1)

variable {x y : Row} {j : Int} {b d : Bool} {w : Nat → Op} {n : Nat}

theorem Sender.belt (h : Sender x j b w n) (a : boot y j d)
    (u : ∀i,i<j → y i=frame x 60 i) :
    Belt y (j+456) (commands w n) (n+2) := by
  intro k l
  cases k with
  | zero =>
    rw [show cut (j+456) (0+1)=j by unfold cut;omega]
    exact a.1
  | succ k =>
    have z : Slot (frame x 60) (cut j (k+1)) (data w n k) := by
      have c := h.chain k (by omega)
      cases k with
      | zero =>
        apply c.fresh (d:=Thread.flip)
        rw [show cut j (0+1)+456=j by unfold cut;omega]
        exact h.gate.1.replace (by decide) leads
      | succ k =>
        apply c.fresh (d:=data w n k)
        rw [show cut j (k+1+1)+456=cut j (k+1) by unfold cut;omega]
        exact fun r l => h.chain k (by omega) r (by omega)
    intro i r
    change i<456 at r
    rw [show cut (j+456) (k+1+1)=cut j (k+1) by unfold cut;omega,u _ (by unfold cut;omega)]
    exact z i r

theorem Sender.go (h : Sender x j b w n) (a : boot y j d)
    (u : ∀i,i<j → y i=frame x 60 i) :
    (∀i,i≤n → Register (frame y (312*(i+1))) (cut j i) (folded d w i)) ∧
    Before y (cut j (n+1)) 0 (312*(n+2)) ∧
    Register (frame y (312*(n+2))) (cut j (n+1)) (folded d w n) := by
  have g := h.belt a u
  constructor
  · intro i l
    have z := (g.visit a.2 (i:=i+1) (by omega)).1
    rw [correct w n d l,show cut (j+456) (i+1)=cut j i by unfold cut;omega] at z
    exact z
  have f := g.shield a.2 (by rw [commands,data,if_neg (by omega)]) (Nat.le_refl _)
  have r := (g.visit a.2 (Nat.le_refl _)).1
  rw [result] at r
  rw [show cut (j+456) (n+2)=cut j (n+1) by unfold cut;omega] at f r
  exact ⟨f,r⟩

theorem Sender.run (h : Sender x j b w n) :
    (∀i,i≤n → Register (frame x (Thread.due i)) (cut j i) (folded b w i)) ∧
    Before x (cut j (n+1)) 0 (span n) ∧
    Register (frame x (span n)) (cut j (n+1)) (folded b w n) := by
  obtain ⟨f,g,u⟩ := h.go h.gate.original (fun _ _ => rfl)
  have l := h.chain n (by omega)
  rw [data,if_neg (by omega)] at l
  refine ⟨?_,l.early.join (by decide) g,?_⟩
  · intro i z
    rw [Thread.due,Ruler.add]
    exact f i z
  rw [span,Ruler.add]
  exact u

theorem Sender.switched (h : Sender x j b w n) (d : Bool) :
    let y := edit x j d
    (∀i,i≤n → Register (frame y (Thread.due i-41)) (cut j i) (folded d w i)) ∧
    Register (frame y (span n-41)) (cut j (n+1)) (folded d w n) ∧
    ∀i,i<cut j (n+1) → frame y (span n-41) i=frame x (span n) i := by
  have z : ∀i,i<j → frame (edit x j d) 19 i=frame x 60 i := by
    intro i l
    rw [show frame x 60=frame (frame x 41) 19 from Ruler.add x 41 19]
    apply light_cone
    intro r _ f
    rw [edit,Forward.put,if_neg (by omega)]
  obtain ⟨f,g,u⟩ := h.go (h.gate.switched d) z
  have m := (h.go h.gate.original (fun _ _ => rfl)).2.1
  dsimp only
  rw [show span n-41=19+312*(n+2) by unfold span;omega,span,Ruler.add,Ruler.add x]
  refine ⟨?_,u,g.equal m (fun _ l => z _ (by unfold cut at l;omega))⟩
  intro i l
  rw [show Thread.due i-41=19+312*(i+1) by unfold Thread.due;omega,Ruler.add]
  exact f i l

end Rule30.TrackSpool.Spindle.Watch
