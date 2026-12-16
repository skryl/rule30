import Rule30.MovingReelPassage

/-! The three neighboring first-layer answers now start a chain of
arbitrary length. The lower tape supplies two fresh literals per step. -/
namespace Rule30.MovingReel
open HiddenTile

def station (x : Row) : Row := fun i => run x 103081 (i-47572)

def program (b c d e : Bool) (p : Pairs) :=
  Holly.loadAll (front b c d e) (openEnd (c ^^ e) (deck p 0))

def path (a b c d e : Bool) (p : Pairs) := layout a b c (program b c d e p)

variable {x : Row} {a b c d e : Bool} {p : Pairs}

theorem continued {f : Bool}
    (h : Holly.Packet x (program b c d e p) (inlet f)) :
    Live (exitRow (Recurrent.frame x 7922)) p f (rule b c d) (rule c d e) := by
  have v : Holly.Packet x
      (Holly.loadAll (front b c d e ++ []) (openEnd (c ^^ e) (deck p 0))) (inlet f) :=
    by rw [List.append_nil];exact h
  have r := Holly.execute (fs:=front b c d e) (gs:=[]) v
  rw [front.orders,show (front b c d e).length=9 by rfl,Holly.loadAll] at r
  have t := through r (exitChoice b c d e)
  rw [←Recurrent.frame_add] at t
  exact t

theorem station.eq (x : Row) :
    station x=exitRow (Recurrent.frame (enter (run x 80)) 7922) := by
  funext i
  rw [station,exitRow,show 80=11+69 by decide,run_add,placed,←run_add,
    show i-6-47566=i-47572 by omega]

theorem Linked.live (h : Linked x (program b c d e p) a b c) :
    Live (station x) p (rule a b c) (rule b c d) (rule c d e) := by
  rw [station.eq]
  have v := h.packet
  rw [h.first] at v
  exact continued v

theorem Linked.switched (h : Linked x (program b c d e p) a b c) (z : Bool) :
    Live (fun i => run (launch x z) 103070 (i-47572)) p
      (rule a b c ^^ z) (rule b c d) (rule c d e) := by
  have r := continued (h.receive z)
  have t : exitRow (Recurrent.frame (enter (run (edit (run x 11) z) 69)) 7922)=
      fun i => run (launch x z) 103070 (i-47572) := by
    funext i
    rw [exitRow,MovingReel.placed,show i-6-47566=i-47572 by omega]
    rfl
  rwa [t] at r

theorem Linked.lamps (h : Linked x (program b c d e p) a b c) (k : Nat) :
    run x (103085+5*k) (-47572-3*↑k)=
      high p (rule a b c) (rule b c d) (rule c d e) (k+1) := by
  have u := h.live.read k
  unfold station at u
  rw [Recurrent.translate,←run_add,show 103081+(5*k+4)=103085+5*k by omega,
    show -3*↑k-47572= -47572-3*↑k by omega] at u
  exact u

theorem levels (a b c d e : Bool) (p : Pairs) (k : Nat) :
    run (path a b c d e p) (103085+5*k) (-47572-3*↑k)=
      high p (rule a b c) (rule b c d) (rule c d e) (k+1) :=
  (linked a b c (program b c d e p)).lamps k

end Rule30.MovingReel
