import Rule30.ForwardLoomCycleExcursion

/-! The same local contact decodes a vacancy, an ordinary 0001,
or the two adjacent ones of the literal marked appendant. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

def output (X : Row) := if X 0 then [] else if X 1 then flag X else returned X
def value (q c : Bool) : Word := if c then if q then loop else [true,true] else []

def Offer (X : Row) (q c : Bool) :=
  X 0=(!c) ∧ output X=value q c ∧
  (c=true → east X=[!q,false,true,!q])

variable {o q c : Bool} {x : Nat}

theorem readyValue (h : low (ready o q c) x) (u : Rail) :
    east (build u x)=[false,if c then q else (q ^^ o),false,true] := by
  cases c
  · exact homeValue h _
  exact activeValue h _

theorem space (o : Bool) (h : low (latched q) x) (u : Rail) :
    let X := Recall.line (tail o true) u x
    let Y := build (Recall.pre (finish o) u) (Store.feed cross x)
    Route X 2 Y ∧ east Y=[!q,false,true,!q] ∧ Y 0=false ∧ Y (-1)=true := by
  have a := present q h
  dsimp only
  rw [tail,if_pos rfl,combine]
  refine ⟨Walk.motion (present q) (rhythm _) rfl h _,markedValue a.2 _,?_⟩
  cases o <;> exact ⟨rfl,rfl⟩

theorem quiet (h : low (home q) x) (u : Rail) (o : Bool) :
    run (Recall.line (tail o false) u x) 4 0=true := by
  have a := (Walk.join (remember q) (remember q) h).1
  let m := hold++hold
  have r : m=[true,true,false,true]++m.drop 4 := rfl
  change Recall.Clean m x at a
  rw [r] at a
  have d := (show Recall.Clean [true,true,false,true] x from
    ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,True.intro⟩)
  change run (Recall.line m u x) 4 0=true
  rw [r,combine,show 4=[true,true,false,true].length from rfl,(d.done _).eq]
  rfl

theorem offer (h : low (ready o q c) x) (u : Rail) :
    Offer (run (Recall.line (tail o c) u x) 4) q c := by
  cases c
  · have a := quiet (q:=q ^^ o) h u o
    exact ⟨a,by rw [output,a];rfl,by simp⟩
  obtain ⟨a,b,d,_⟩ := space o (q:=q) h u
  rw [show 4=2*2 from rfl,a.eq]
  refine ⟨d,?_,fun _ => b⟩
  simp only [east,List.cons.injEq,and_true] at b
  rw [output,flag,returned,d,b.1,b.2.1,b.2.2.1,b.2.2.2]
  cases q <;> rfl

theorem gate (h : low (home (q ^^ o)) x) (c : Bool) (u : Rail) :
    let X := Recall.line (Cycle.frame o c) u x
    ∃y,low (ready o q c) y ∧
      Route X 9 (Recall.line (tail o c) u y) := by
  dsimp only
  rw [Cycle.frame,combine]
  exact ⟨_,(arrive o q c h).2,Walk.motion (arrive o q c) (rhythmReturn _) rfl h _⟩

theorem outputFrame (h : low (home (q ^^ o)) x) (c : Bool) (u : Rail) :
    let X := Recall.line (Cycle.frame o c) u x
    Tour X (q ^^ o) ∧
    east (run X 18)=[false,if c then q else (q ^^ o),false,true] ∧
    Offer (run X 22) q c := by
  obtain ⟨y,k,e⟩ := gate h c u
  dsimp only
  rw [show 22=2*9+4 from rfl,run_add,show 18=2*9 from rfl,e.eq]
  refine ⟨?_,readyValue k _,offer k u⟩
  rw [Cycle.frame,combine]
  exact tour h _ _

end Rule30.ForwardLoom.Cycle
