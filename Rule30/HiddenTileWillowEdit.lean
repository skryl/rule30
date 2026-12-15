import Rule30.HiddenTileWillowBoard

/-! A single physical edit at the child contact changes only the
transition at that contact. The whole later rack remains live. -/
namespace Rule30.HiddenTile.Willow
open Recurrent (frame)
open Fir (view)

def child (k : Nat) := 416*k+234
def place (k : Nat) : Int := -192*↑k-119
def edit (x : Row) (k : Nat) := Alder.change x (child k) (place k)
def next (x : Row) (k : Nat) := frame (Mast.flip (contactAt (atTurn x k)) (-11)) 14
def modified (ps : List Job) (q : Job) (qs : List Job) (i : Slot) :=
  eval qs (q.apply (!q.datum) (eval ps i))

variable {x : Row} {ps qs : List Job} {q : Job} {i : Slot} {p : Test}

theorem here (x : Row) (k : Nat) :
    contactAt (atTurn x k)=view (run x (child k)) (-192*↑k-108) := by
  funext j
  rw [contactAt,atTurn.actual,frame,Fir.view_run,←run_add,view,view,child]
  congr 1;omega

theorem before (x : Row) (k : Nat) :
    observe (atTurn x k)=view (run x (416*k+136)) (-192*↑k-244) := by
  have h : frame (atTurn x k) 10=view (run x (416*k+130)) (-192*↑k-60) := by
    funext j
    rw [frame,atTurn.actual,Fir.view_run,←run_add,view,view];congr 1;omega
  funext j
  rw [observe,tape,h,Fir.view_run,←run_add,view,view,view]
  congr 1;omega

theorem view_flip (x : Row) (a j : Int) :
    Mast.flip (view x a) j=view (Mast.flip x (a+j)) a := by
  funext i
  simp [Mast.flip,view]

theorem view_change (x : Row) (a : Int) (d : Nat) (j : Int) (t : Nat) :
    view (Alder.change x d j t) a=Alder.change (view x a) d (j-a) t := by
  rw [Alder.change,Alder.change]
  split
  · rw [Fir.view_run]
  rw [Fir.view_run,view_flip,Fir.view_run,show a+(j-a)=j by omega]

theorem restarted (x : Row) (k : Nat) (t : Nat) :
    run (next x k) t=view (edit x k (416*(k+1)+t)) (-192*↑(k+1:Nat)) := by
  have h : next x k=view (edit x k (416*(k+1))) (-192*↑(k+1:Nat)) := by
    funext j
    rw [next,here,view_flip,frame,Fir.view_run,view,edit,Alder.change,
      if_neg (by unfold child;omega),view,
      show 416*(k+1)-child k=13*14 by unfold child;omega,
      show (-192:Int)*↑k-108+ -11=place k by unfold place;omega]
    congr 1;omega
  rw [h,Fir.view_run,edit,Pine.afterEdit _ _ _ (by unfold child;omega)]

theorem Loaded.suffix (g : Loaded x i (ps++q::qs) p) :
    Loaded (next x ps.length) (q.apply (!q.datum) (eval ps i)) qs p :=
  (On.after g).start.edited

end Rule30.HiddenTile.Willow
