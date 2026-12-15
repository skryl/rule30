import Rule30.HiddenTileTwigBoard

/-! A single edit at any occupied writer or child changes that
turn's first input to false. Every following map still acts
on the physical register and the terminal uses the new value. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot Test)
open Fir (view)

def adjusted (x : Row) (N k d j : Nat) :=
  Alder.change (centered x N) (tick k d) (site k j+↑(loss N))
def editBoard (x : Row) (N k d j : Nat) :=
  Alder.change x (tick k d) (↑(center N)+site k j)
def modified (f : Feed) (i : Slot) (k m : Nat) :=
  state f (k+1) (reset f 0 i k) m

variable {x : Row} {f : Feed} {N k d j m : Nat} {i : Slot} {p : Test}

theorem Loaded.restarted (g : Loaded x f (k+1+m) i p) (a : marked x k) (s : Strike d j) :
    Final (orbit (resume x k d j) m) (modified f i k m) p := by
  have h := Aligned.later g (cover (n:=0) (k:=k+1+m) f p (by omega)) a s
  rw [Aligned,ending,Nat.zero_add,Nat.sub_self,fold] at h
  exact h

theorem recovered (x : Row) (k m d j : Nat) (s : Strike d j) :
    adjusted x (k+1+m) k d j (finish (k+1+m))=
      run (centered (resume x k d j) m) (finish m) := by
  have a : finish (k+1+m)=23509*(k+1)+finish m := by unfold finish;omega
  rw [adjusted,centered,centered,show site k j+↑(loss (k+1+m))=
    site k j-(-↑(loss (k+1+m))) by omega,←Willow.view_change,
    Fir.view_run,resume.run _ _ _ _ _ s,a]
  funext r
  rw [view,view,view,veto]
  congr 1
  unfold loss
  omega

theorem Loaded.revised (g : Loaded x f (k+1+m) i p) (a : marked x k) (s : Strike d j) :
    Elm.Station (adjusted x (k+1+m) k d j) (finish (k+1+m))
      (p (modified f i k m)) := by
  apply g.output.modified
  · change Elm.Output (adjusted x (k+1+m) k d j) _ _
    rw [Elm.Output,recovered _ _ _ _ _ s,←presentation]
    exact (g.restarted a s).launch
  · unfold tick finish
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  unfold loss site
  omega

theorem editedBoard (f : Feed) (N : Nat) (i : Slot) (p : Test) (k d j : Nat) :
    editBoard (board f N i p) N k d j=
      Elm.look (adjusted (row f N i p) N k d j) (finish N) := by
  funext t
  rw [editBoard,Elm.look,adjusted,Willow.view_change]
  have h : view (centered (row f N i p) N) (Elm.site (finish N))=board f N i p := by
    funext a
    rw [board,centered,view,view,view,origin]
    congr 1;omega
  rw [h,origin]
  rw [show ↑(loss N)-Elm.site (finish N)+site k j=
    site k j+↑(loss N)-Elm.site (finish N) by omega]

theorem intervention (a : marked (row f (k+1+m) i p) k) (s : Strike d j) :
    Recorded (editBoard (board f (k+1+m) i p) (k+1+m) k d j)
      (k+1+m) (p (modified f i k m)) := by
  rw [editedBoard]
  exact record ((placed f (k+1+m) i p).revised a s)

end Rule30.HiddenTile.Twig
