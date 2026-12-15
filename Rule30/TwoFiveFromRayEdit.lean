import Rule30.TwoFiveFromRay

/-!
The extreme right point of the backward cone at an intermediate
time may be edited. The remaining controller and the all-time
exclusion proof still apply, with no reinstallation.
-/
namespace Rule30.Two.Feedback.Five.FromRay
open Recurrent
def change (x : Row) (u : Nat) (p : Int) := toggle (Ruler.frame x u) p

def offset (t : Nat) (d : Device) : Int :=
  let m := Receiver.rounds t
  6*↑(Handoff.span m d+Handoff.delay m d)

def physicalEdit (x : Row) (o : Int) (t : Nat) (d : Device) (u : Nat) (p : Int) :=
  toggle (run (board x o t d) u) (p+↑u+distance o t d)

private theorem translate_edit (x : Row) (u : Nat) (j p : Int) :
    toggle (run (fun i => x (i-j)) u) (p+↑u+j)=fun i => change x u p (i-(↑u+j)) := by
  funext i
  unfold change toggle Ruler.frame
  rw [translate,show i-(↑u+j)+↑u=i-j by omega]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem physical_after (x : Row) (o : Int) (t : Nat) (d : Device) (u : Nat) (p : Int)
    (v : Nat) (i : Int) :
    run (physicalEdit x o t d u p) v (i+↑(u+v)+distance o t d)=Ruler.frame (change x u p) v i := by
  rw [physicalEdit,show board x o t d=fun i => x (i-distance o t d) from funext (position x o t d),
    translate_edit,translate,
    show i+↑(u+v)+distance o t d-(↑u+distance o t d)=i+↑v by omega]
  rfl

private def resume (x : Row) (o : Int) (t u : Nat) (p : Int) :=
  toggle (run (seed x o t) u) (p+↑u+origin o t)

private theorem placed (x : Row) (o : Int) (t : Nat) (d : Device) (u : Nat) (p : Int) :
    physicalEdit x o t d u p=Receiver.board t d (resume x o t u p) := by
  have a : board x o t d=fun i => seed x o t (i-offset t d) := rfl
  funext i
  change toggle _ _ _=resume x o t u p (i-offset t d)
  rw [a,toggle,translate,resume,toggle,show distance o t d=origin o t+offset t d by rfl]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

private theorem reenter (x : Row) (o : Int) {t u : Nat} (p : Int) (hu : u≤t) (i : Int) :
    Receiver.focus t (run (resume x o t u p) (t-u)) i=Ruler.frame (change x u p) (t-u) (i+o) := by
  unfold Receiver.focus resume seed
  rw [translate_edit,translate,Ruler.frame,
    show i+Receiver.site t-(↑u+origin o t)=i+o+↑(t-u) by unfold origin;omega]

variable {x : Row} {o p : Int} {t u : Nat} {d : Device}

/-- An interior edit may also be used if it arrives with the controller
    intact and leaves the early exclusion strip unaffected. -/
theorem Good.interior (h : Good x o t d) (hu : u≤t)
    (early : -↑u≤p+↑u+origin o t)
    (same : ∀ i<o, Ruler.frame (change x u p) (t-u) i=Ruler.frame x t i) (v : Nat) :
    detector.fires (run (physicalEdit x o t d u p) v) ↔
      u+v=Receiver.date t d ∧
        d.action (Receiver.result (Ruler.frame (change x u p) (t-u) o))=0 := by
  let z := resume x o t u p
  let m := Receiver.rounds t
  have a := Receiver.timing t
  have b : t≤13*m := by unfold m Receiver.rounds;omega
  have c : Receiver.Ready (run z (t-u)) t d := by
    intro i hi
    unfold z
    rw [reenter x o p hu i]
    have e := h (i+o) (by omega)
    rw [Int.add_sub_cancel] at e
    exact (same _ (by omega)).trans e
  have q := Receiver.transfer c
  have value := reenter x o p hu 0
  rw [Receiver.focus,Int.zero_add,Int.zero_add] at value
  have j : Handoff.arrival m t (run z (t-u))=Handoff.arrival m u z := by
    funext i
    rw [Handoff.arrival,Handoff.arrival,←run_add,show t-u+(13*m-t)=13*m-u by omega]
  change d.Live (Handoff.arrival m t (run z (t-u))) _ (Receiver.result (run z (t-u) _)) at q
  rw [j] at q
  have g : ∀ i< -(u:Int), z i=run (seed x o t) u i := by
    intro i hi
    exact if_neg (by omega : i≠p+↑u+origin o t)
  rw [placed,←value]
  exact Handoff.resumed (Handoff.guarded (Receiver.live h.ready)) (Nat.le_trans hu b) g q v

theorem Good.intervene (h : Good x o t d) (hu : u≤t)
    (edge : p=o+2*↑(t-u)) (v : Nat) :
    detector.fires (run (physicalEdit x o t d u p) v) ↔
      u+v=Receiver.date t d ∧
        d.action (Receiver.result (Ruler.frame (change x u p) (t-u) o))=0 := by
  have a := Receiver.timing t
  apply h.interior hu (by unfold origin;omega) _ v
  intro i hi
  rw [show Ruler.frame x t=Ruler.frame (Ruler.frame x u) (t-u) by
    rw [←Ruler.add,show u+(t-u)=t by omega]]
  apply light_cone
  intro j _ hj
  exact if_neg (by omega : j≠p)

end Rule30.Two.Feedback.Five.FromRay
