import Rule30.HiddenTileWillowEdit

/-! Exact output of the physical edited history, including the
station before the edit and for all later time. -/
namespace Rule30.HiddenTile.Willow
open Fir (view)

def adjusted (x : Row) (n k : Nat) :=
  Alder.change (centered x n) (child k) (place k+↑(loss n))
def veto (x : Row) (n k : Nat) := Alder.change x (child k) (↑(center n)+place k)

variable {x : Row} {i : Slot} {p : Test} {ps qs : List Job} {q : Job}

theorem resume (x : Row) (k m : Nat) :
    adjusted x (k+(m+1)) k (finish (k+(m+1)))=
      run (centered (next x k) m) (finish m) := by
  have a : finish (k+(m+1))=416*(k+1)+finish m := by unfold finish;omega
  rw [adjusted,centered,centered,show place k+↑(loss (k+(m+1)))=
    place k-(-↑(loss (k+(m+1)))) by omega,←view_change,
    Fir.view_run,restarted,a]
  funext j
  rw [view,view,view,edit]
  congr 1
  unfold loss
  omega

theorem Loaded.revised (g : Loaded x i (ps++q::qs) p) :
    Elm.Station (adjusted x (ps++q::qs).length ps.length) (finish (ps++q::qs).length)
      (p (modified ps q qs i)) := by
  apply g.output.modified
  · change Elm.Output (adjusted x (ps++q::qs).length ps.length) _ _
    rw [Elm.Output,List.length_append,List.length_cons,resume]
    exact g.suffix.output
  · rw [List.length_append,List.length_cons]
    unfold child finish
    omega
  rw [List.length_append,List.length_cons]
  unfold loss place
  omega

theorem editedBoard (qs : List Job) (i : Slot) (p : Test) (k : Nat) :
    veto (board qs i p) qs.length k=
      Elm.look (adjusted (start qs i p) qs.length k) (finish qs.length) := by
  funext t
  rw [veto,Elm.look,adjusted,view_change]
  have h : view (centered (start qs i p) qs.length) (Elm.site (finish qs.length))=board qs i p := by
    funext j
    rw [board,centered,view,view,view,origin]
    congr 1
    omega
  rw [h,origin]
  rw [show ↑(loss qs.length)-Elm.site (finish qs.length)+place k=
    place k+↑(loss qs.length)-Elm.site (finish qs.length) by omega]

theorem intervention (ps : List Job) (q : Job) (qs : List Job) (i : Slot) (p : Test) :
    Recorded (veto (board (ps++q::qs) i p) (ps++q::qs).length ps.length)
      (ps++q::qs).length (p (modified ps q qs i)) := by
  rw [editedBoard]
  exact record (initial (ps++q::qs) i p).revised

end Rule30.HiddenTile.Willow
