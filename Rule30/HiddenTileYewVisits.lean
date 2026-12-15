import Rule30.HiddenTileYewCode

/-! Locate every raw aperture by its actual preceding arrivals.
The next origin is determined at the first differing bit of the
observed pair. Arrival constants use just the count of remaining
jobs. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card)
open Fir (view)
open Oak (Strike)

def before : List Bool → List Bool → Nat
  | [],_ => 0
  | b::bs,cs => ticks (loc (bs++cs)) b+before bs cs
def raysBefore : List Bool → List Bool → Nat
  | [],_ => 0
  | _::bs,cs => stride (loc (bs++cs))+raysBefore bs cs
def atSite (bs cs : List Bool) : Int := ↑(before bs cs)-↑(raysBefore bs cs)
def stateAt (x : Row) (bs cs : List Bool) :=
  view (run x (before bs cs)) (atSite bs cs)
def visit (q : Card) (bs cs : List Bool) := stateAt ((code q).row (bs++cs)) bs cs

variable {x : Row} {q : Card} {b : Bool} {bs cs : List Bool} {d k : Nat}

theorem again (x : Row) (b : Bool) (bs cs : List Bool) :
    stateAt x (b::bs) cs=stateAt (pass x (loc (bs++cs)) b) bs cs := by
  funext i
  rw [stateAt,stateAt,move,Fir.view_run,←run_add,before,view,view,view,stepBy,atSite,atSite,
    before,raysBefore]
  congr 1;omega

theorem Ready.partialRun (h : Ready x q (bs++cs)) : Ready (stateAt x bs cs) q cs := by
  induction bs generalizing x with
  | nil =>
    rw [show stateAt x [] cs=x by funext i;simp [stateAt,atSite,before,raysBefore,view,run]]
    exact h
  | cons b bs ih =>
    rw [List.cons_append] at h
    rw [again]
    exact ih h.next

theorem split (x : Row) (bs cs : List Bool) :
    collect x (bs++cs)=collect (stateAt x bs cs) cs := by
  induction bs generalizing x with
  | nil =>
    rw [show stateAt x [] cs=x by funext i;simp [stateAt,atSite,before,raysBefore,view,run]]
    rfl
  | cons b bs ih => rw [List.cons_append,collect,again,ih]

theorem turn (q : Card) (b : Bool) (bs cs : List Bool) (t : Nat) :
    let z := visit q bs (b::cs)
    Spruce.Window (Oak.window z) b ∧ (Cedar.occupied (Oak.window z) ↔ b=true) ∧
    (Listen (outlet z) (loc cs) t ↔ t=delay (loc cs) b) ∧
    pass z (loc cs) b 0=(!b) := by
  have a := (installed q (bs++b::cs)).partialRun (bs:=bs) (cs:=b::cs)
  exact ⟨a.window,a.value,a.listen _⟩

theorem edited (q : Card) (bs cs : List Bool) (h : Strike d k) :
    let z := visit q bs (true::cs)
    let y := dock (cancel z d k) (loc cs) false
    let v := collect y cs
    unpack q v (cs.length+1)=false::cs ∧
    Ready v q [] ∧ v (address q cs)≠origin q (bs++true::cs) (address q cs) := by
  have a := (installed q (bs++true::cs)).partialRun (bs:=bs) (cs:=true::cs)
  have e := a.changed h
  rw [origin,←orbit,split _ bs (true::cs)]
  exact ⟨a.rewrite h,e.1.done,Ne.symm e.2.2.1⟩

end Rule30.HiddenTile.Yew
