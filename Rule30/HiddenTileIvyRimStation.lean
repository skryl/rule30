import Rule30.HiddenTileIvyRimTrace

/-! Translate once at installation. The protected sensor and its
live input are now sites 0 and 1. The data pins are 16846 and 16847. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older newer)
open Twig (Feed state input Raw)
open Fir (view)

def atZero (e : Encoding) : Encoding := {e with start := fun w => e.start w-10}
def block (x : Row) := view x 16846
def Ready (x : Row) (f : Feed) (i : Slot) := Literal.Starts (block x) f i
def pins (e : Encoding) :=
  ∀w v j,e.row w j≠e.row v j ↔
    (j=16846 ∧ w[0]?.getD false≠v[0]?.getD false) ∨
    (j=16847 ∧ w[1]?.getD false≠v[1]?.getD false)
def inspect (x : Row) (k : Nat) := window (block x) k
def cells (r : Nat → Row) (k : Nat) :=
  if k=0 then Willow.pair (r 0 16846) (r 0 16847)
  else Willow.pair (r (period*k) 16850) (r (period*k) 16853)
def mark (k : Nat) := period*k+24460
def tap (k : Nat) := period*k+24520
def drop (x : Row) (k : Nat) := Alder.change x (tap k) 1

variable {x : Row} {f : Feed} {i : Slot} {k p : Nat}

theorem atZero.actual (e : Encoding) (w : List Bool) (j : Int) :
    (atZero e).row w j=e.row w (j+10) := by
  rw [atZero,Encoding.row,Encoding.row]
  simp only [show j<e.start w-10 ↔ j+10<e.start w by omega,
    show j-(e.start w-10)=j+10-e.start w by omega,
    show e.start w-10-j=e.start w-(j+10) by omega]

theorem install (a : Repeats f 0 p) :
    ∃e : Encoding,pins e ∧ ∀w,Ready (e.row w) f (input w) := by
  obtain ⟨e,g,h⟩ := Literal.installation a
  refine ⟨atZero e,?_,?_⟩
  · intro w v j
    rw [atZero.actual,atZero.actual,g]
    simp only [show j+10=16856 ↔ j=16846 by omega,show j+10=16857 ↔ j=16847 by omega]
  intro w
  have q : block ((atZero e).row w)=machine (e.row w) := by
    funext i
    rw [block,view,atZero.actual,machine,view]
    congr 1;omega
  rw [Ready,q]
  exact h w

theorem Ready.stage (g : Ready x f i) (k : Nat) :
    Literal.Stage (orbit (block x) k) (state f 0 i k) (f k) (supply f (k+1)) :=
  Literal.Starts.stage g k

theorem Ready.stored (g : Ready x f i) (k : Nat) :
    cells (run x) k=state f 0 i k := by
  by_cases a : k=0
  · subst k
    have p : run x 0 16846=older i := (g.2 0 (by decide)).symm.trans (Literal.bits i).1
    have q : run x 0 16847=newer i := (g.2 1 (by decide)).symm.trans (Literal.bits i).2.1
    rw [cells,if_pos rfl,p,q,Twig.pair.restore]
    rfl
  have h := Willow.cells (Literal.Starts.after g (show 0<k by omega))
  rw [orbit,block,Fir.view_run,view,view] at h
  rw [cells,if_neg a,show run x (period*k) 16850=_ from h.1,
    show run x (period*k) 16853=_ from h.2,Twig.pair.restore]

theorem Ready.raw (g : Ready x f i) (k : Nat) :
    Raw (inspect x k) (older (state f 0 i k)) := Twig.raw (g.stage k).ready.window

theorem position (x : Row) (k : Nat) :
    inspect x k 29=run x (period*k+15977) 1630 ∧
    Cedar.result (inspect x k)=run x (period*k+16075) 1723 := by
  have q := coordinates (block x) k
  rw [block,Fir.view_run,Fir.view_run,view,view] at q
  exact q

theorem snapshot (x : Row) (k t : Nat) (j : Int) :
    run x (period*k+t) j=run (orbit (block x) k) t (sensor+j) := by
  rw [orbit,←run_add,block,Fir.view_run,view,sensor]
  congr 1;omega

theorem Ready.branch (g : Ready x f i) (k : Nat) :
    run x (mark k) 0=(!older (state f 0 i k)) := by
  rw [mark,snapshot,Int.add_zero]
  exact Rim.branch (g.stage k)

theorem Ready.touch (g : Ready x f i) {b : Bool} (l : state f 0 i k=on b)
    {u : Nat} (a : u<3) :
    run x (tap k+2*u) 0=true ∧ run x (tap k+2*u) 1=b := by
  have h := g.stage k
  rw [l] at h
  rw [tap,Nat.add_assoc,snapshot,snapshot,Int.add_zero]
  exact active h a

end Rule30.HiddenTile.Ivy.Rim
