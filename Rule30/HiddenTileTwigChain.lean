import Rule30.HiddenTileTwigPeriod

/-! Each next raw writer and the occupancy it generates are a
chosen binary function of the two preceding physical samples.
The function may vary freely from one turn to the next. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair older newer)
open Spruce (Window reader)
open Fir (view)

abbrev Rule := Bool → Bool → Bool
abbrev Rules := Nat → Rule
def step (r : Rule) (i : Slot) := pair (r (older i) (newer i)) (older i)
def compile (r : Rules) : Feed := fun k => step (r k)
def symbol (x : Row) (k : Nat) := Cedar.result (window x k)
def previous (x : Row) (k : Nat) := orbit x k 7

def Raw (y : Row) (a : Bool) :=
  Window y a ∧ (∀b,reader.parse y 0 [b]=true ↔ b=a) ∧
    y 29=a ∧ Cedar.result y=a ∧ (Cedar.occupied y ↔ a=true)

def editedWindow (x : Row) (k d j m : Nat) :=
  view (veto x k d j (23509*m+15977)) (-15976*↑m-15245)

variable {x y : Row} {p : Supply} {n k d j : Nat} {i : Slot} {r : Rules}

theorem raw {a : Bool} (h : Window y a) : Raw y a :=
  ⟨h,Cedar.parsed h,h.firstBit,h.lastBit,(Cedar.transcript h 0).2.2.2.2.2⟩

theorem Aligned.atSample (g : Aligned x p n i) {f : Feed} (h : Covers p f n (k+1)) :
    Raw (window x k) (Twig.symbol x k) := by
  unfold Twig.symbol
  rw [(g.command h).2.2.1]
  exact raw (g.command h).1

theorem Aligned.rewrite (g : Aligned x p n i) (h : Covers p (compile r) n (k+2)) :
    Raw (window x (k+1)) (r (n+k) (symbol x k) (previous x k)) ∧
    previous x (k+1)=symbol x k := by
  have q := g.nextWriter h
  have e := g.incoming (f:=compile r) (k:=k) (fun u a b => h _ a (by omega))
  simp only [compile,step,Willow.pair.left,Willow.pair.right] at q e
  exact ⟨raw q.1,e.2⟩

theorem Aligned.generated (g : Aligned x p n i) (h : Covers p (compile r) n (k+3)) :
    Raw (window x (k+2)) (r (n+k+1) (symbol x (k+1)) (symbol x k)) := by
  have a := g.rewrite (r:=r) (k:=k) (fun u l v => h _ l (by omega))
  have b := (g.rewrite (k:=k+1) h).1
  rwa [a.2,←Nat.add_assoc] at b

set_option maxRecDepth 4000 in
theorem newWindow (x : Row) (k d j m : Nat) (s : Strike d j) :
    window (resume x k d j) m=editedWindow x k d j (k+1+m) := by
  funext i
  rw [window,read.actual,orbit,Fir.view_run,←run_add,resume.run _ _ _ _ _ s,
      editedWindow,duration,shift]
  simp only [view]
  rw [show 23509*(k+1)+(23509*m+15977)=23509*(k+1+m)+15977 by omega]
  congr 1;omega

theorem Aligned.intervened (g : Aligned x p n i) (h : Covers p (compile r) n (k+2))
    (a : marked x k) (s : Strike d j) :
    Raw (editedWindow x k d j (k+1)) (r (n+k) false (previous x k)) ∧
    resume x k d j 7=false := by
  have b := g.changed (f:=compile r) (fun u l v => h _ l (by omega)) a s
  have c := b.command (f:=compile r) (k:=0) (fun u l v => h _ (by omega) (by omega))
  have e := Willow.cells b
  have t := (g.stored (f:=compile r) (k:=k) (fun u l v => h _ l (by omega))).2
  rw [newWindow _ _ _ _ _ s] at c
  simp only [state,reset,compile,step,Willow.pair.left,Willow.pair.right] at c e
  rw [previous,t]
  exact ⟨raw c.1,e.2⟩

theorem Aligned.unbounded (g : Aligned x (supply (compile r)) n i) (k : Nat) :
    Raw (window x (k+2)) (r (n+k+1) (symbol x (k+1)) (symbol x k)) :=
  g.generated (unlimited (compile r) n (k+3))

end Rule30.HiddenTile.Twig
