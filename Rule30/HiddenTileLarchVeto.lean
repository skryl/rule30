import Rule30.HiddenTileLarchRelease

/-! A single diagnostic edit at the transmitter. It leaves the
same receiver running, delays the first contact and suppresses
the occupied launch at that later contact as well. -/
namespace Rule30.HiddenTile.Larch
open Fir (view)
open Oak (Strike)
open Yew (ray stride panel cancel)
open Ruler (frame)

def edit (w k d j : Nat) :=
  Yew.change (board w k true) 0 (address w k) d j

variable {w k d j : Nat} {x : Row}

theorem Base.veto (g : Base x true w k) (a : Strike d j) :
    Sent (cancel x d j) false w k := by
  let z := Yew.graft x (source w k)
  have e : Yew.Entry z true identity (mount (span w k)) :=
    ⟨g.1,fun _ h => if_pos h⟩
  have h := e.canceled (identity.use _) a
  have f (i : Int) (l : ray (span w k)+1-↑w≤i) :
      cancel x d j i=cancel z d j i := by
    rw [cancel,cancel,view,view]
    apply Birch.editCone
    intro r p _
    rw [Elm.arrive,Elm.arrive,view,view]
    apply light_cone
    intro v b _
    unfold z Yew.graft
    split
    · exact g.2 _ (by unfold address;rw [Int.natCast_add,stride.eq];omega) (by assumption)
    rfl
  refine ⟨fun i l u => (f _ l).trans (h.1 _ u),?_⟩
  intro i l
  rw [f _ (by unfold ray;omega)]
  exact h.2 _ l

theorem edit.start (w k d j : Nat) :
    receiver (cancel (transmitter (board w k true) w k) d j) w k=
      view (edit w k d j 12965) 12965 := by
  have h := Yew.cancel.viewAt (board w k true) 0 (address w k) d j
  rw [run,Nat.zero_add] at h
  rw [receiver,transmitter,h,edit]
  funext i
  rw [view,view,view,address,stride.eq];congr 1;omega

theorem edit.before (l : 2≤w) (k d j : Nat) : Prelude (edit w k d j) := by
  intro u h
  rw [←(fixed l k true).prelude u h,edit,Yew.change,Alder.change]
  split
  · rfl
  rename_i r
  rw [show u=0+(8642+d)+(u-(0+(8642+d))) by omega,show
    0+(8642+d)+(u-(0+(8642+d)))-(0+(8642+d))=u-(0+(8642+d)) by omega,run_add _ (0+(8642+d)) _]
  apply light_cone
  intro i _ e
  rw [Mast.flip,if_neg (by have := margin w k l;omega)]

theorem edit.tail (w k : Nat) (a : Strike d j) :
    Follow (edit w k d j) (view (edit w k d j 12965) 12965) := by
  intro u
  funext i
  rw [edit,Yew.change,view,Ruler.frame,Pine.afterEdit _ _ _ (by have := a.early;omega),
    Fir.view_run,view]
  congr 1;omega

theorem veto (l : size≤w) (k : Nat) (a : Strike d j) :
    Trace (edit w k d j) w k false := by
  have h : 2≤w := by unfold size at l;omega
  have z := (installed w k true).veto a
  have y := z.ready
  have v := z.cross (by omega)
  rw [edit.start] at y v
  exact report l (edit.before h k d j) (edit.tail _ _ a) y v

end Rule30.HiddenTile.Larch
