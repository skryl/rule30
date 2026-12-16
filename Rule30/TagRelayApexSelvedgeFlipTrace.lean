import Rule30.TagRelayApexSelvedgeCode
import Rule30.TagRelayApexFlip

/-!
A single edit on the generated message of any selected ordinary
Apex command in a finite program. The edited register is legal for
every suffix and the initial western program stays unchanged.
-/
namespace Rule30.TagRelay.Apex.Selvedge.Flip
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase build slide)
open HiddenTile.Fir (view view_run)
open Apex.Flip (date remaining site alternate edit)
set_option Elab.async false

def plan (pre : List Command) (k : Nat) (post : List Command) :=
  pre++command k::post
def when (pre : List Command) (k : Nat) := Sequence.size pre+date k
def boundary (pre : List Command) (k : Nat) := Sequence.size pre+period k
def trial (x : Row) (pre : List Command) (k t : Nat) : Row :=
  if t<when pre k then run x t else run (edit (run x (Sequence.size pre)) k) (t-when pre k)
def output (x : Row) (pre : List Command) (k : Nat) :=
  run (edit (run x (Sequence.size pre)) k) (remaining k)
def changed (pre : List Command) (k : Nat) (i : Nibble) :=
  phase (alternate (Sequence.eval pre i)) k
def target (pre : List Command) (k : Nat) (post : List Command) :=
  Sequence.lay post (finish (adjust (plan pre k post)))

variable {pre post : List Command} {k t : Nat} {x y : Row} {i : Nibble}

theorem ready (g : Installed x (plan pre k post) i) :
    Ready (run x (Sequence.size pre)) (issue k (target pre k post)) (Sequence.eval pre i) := by
  unfold Installed supplyRow plan at g
  rw [Sequence.lay_append] at g
  exact Sequence.send (cs:=pre) g

theorem received (g : Installed x (plan pre k post) i) :
    Rule30.Packet.Has (run x (when pre k)) (site k) 38 (message (Sequence.eval pre i)) := by
  have a := (Apex.Flip.received (ready g)).2
  rw [when,run_add]
  intro j h
  simpa [view] using a j h

theorem single (x : Row) (pre : List Command) (k : Nat) (j : Int) :
    trial x pre k (when pre k) j≠run x (when pre k) j ↔ j=site k := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,when,run_add]
  exact Apex.Flip.single _ _ _

theorem renewed (g : Installed x (plan pre k post) i) :
    Ready (output x pre k) (target pre k post) (changed pre k i) :=
  Apex.Flip.returned (ready g)

theorem original (g : Installed x (plan pre k post) i) :
    Ready (run x (boundary pre k)) (target pre k post) (turn k (Sequence.eval pre i)) := by
  rw [boundary,run_add]
  exact returned (ready g)

theorem suffix (x : Row) (pre : List Command) (k t : Nat) :
    trial x pre k (boundary pre k+t)=run (output x pre k) t := by
  have a : boundary pre k=when pre k+remaining k := by
    rw [boundary,when,Nat.add_assoc,Apex.Flip.time]
  rw [trial,if_neg (by omega),output,←run_add,a,Nat.add_assoc,Nat.add_sub_cancel_left]

private theorem guarded {v : Row} {u : Nat} {a : Nibble} {j : Int}
    (g : Ready x (build k y) i) (h : Ready v (build k y) a)
    (l : u≤16*k) (e : j+7*↑k< -16) : run x u j=run v u j := by
  induction k generalizing x v i a j u with
  | zero =>
    rw [show u=0 by omega,run,run,g.base _ (by omega),h.base _ (by omega)]
  | succ k ih =>
    by_cases p : u≤16
    · apply light_cone
      intro r _ s
      rw [g.base _ (by omega),h.base _ (by omega)]
    rw [build] at g h
    have d := ih g.spin h.spin (u:=u-16) (j:=j+7) (by omega) (by omega)
    rw [slide,slide,view_run,view_run,view,view,←run_add,←run_add,
      show 16+(u-16)=u by omega,show (-7:Int)+(j+7)=j by omega] at d
    exact d

theorem during (g : Ready x (issue k y) i) (l : t≤remaining k) :
    run (edit x k) t sensor=run x (date k+t) sensor := by
  by_cases b : t≤260
  · rw [run_add]
    apply light_cone
    intro r _ s
    exact if_neg (show r≠site k by unfold sensor site at *;omega)
  have q := Apex.Flip.received g
  have a := Apex.Flip.landed q.1 q.2
  have z := landed q.1 q.2
  have e : Recurrent.toggle (view (run x (date k)) (site k)) 0=view (edit x k) (site k) := by
    funext j
    simp [Recurrent.toggle,view,edit,show site k+j=site k ↔ j=0 by omega]
  rw [e] at a
  have w := guarded (k:=k) (y:=y) a z (u:=t-260) (j:=sensor-7*↑k)
    (by unfold remaining at l;omega) (by unfold sensor;omega)
  simp only [view_run,←run_add,view] at w
  have d : site k+(-109+(sensor-7*↑k))=sensor := by unfold site;omega
  rwa [d,show 260+(t-260)=t by omega,show date k+260+(t-260)=date k+t by omega] at w

theorem preserved (g : Installed x (plan pre k post) i) (l : t<boundary pre k+884) :
    trial x pre k t sensor=run x t sensor := by
  by_cases d : t<boundary pre k
  · rw [trial]
    split
    · rfl
    have a := Apex.Flip.time k
    rw [during (ready g) (by unfold boundary when at *;omega),←run_add,
      show Sequence.size pre+(date k+(t-when pre k))=t by unfold when at *;omega]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  rw [suffix,run_add]
  apply light_cone
  intro j _ h
  have e : j<0 := by unfold sensor at h;omega
  exact ((renewed g).base j e).trans ((original g).base j e).symm

end Rule30.TagRelay.Apex.Selvedge.Flip
