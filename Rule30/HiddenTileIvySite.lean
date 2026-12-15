import Rule30.HiddenTileIvyDecode

/-! Translate only the initial row. Site zero is now the
station. The writer and child taps are at sites 1640 and 1733. -/
namespace Rule30.HiddenTile.Ivy
open Fir (view)
open Willow (Slot older)
open Twig (Feed Strike input)

def here (e : Encoding) : Encoding := { e with start := fun w => 16856+e.start w }
def machine (x : Row) := view x 16856
def Ready (x : Row) (f : Feed) (i : Slot) := Aligned (machine x) f 0 i
def aperture (x : Row) (k : Nat) := window (machine x) k
def occupied (x : Row) (k : Nat) := Cedar.occupied (aperture x k)
def sampleAt (x : Row) (k : Nat) := Cedar.result (aperture x k)
def veto (x : Row) (k d j : Nat) :=
  Alder.change x (period*k+(15977+d)) (943+↑j)

variable {x : Row} {i : Slot} {f : Feed} {n p k d j : Nat}

theorem here.actual (e : Encoding) (w : List Bool) :
    machine ((here e).row w)=e.row w := by
  funext a
  rw [machine,view,Encoding.row,Encoding.row,here]
  simp only [show (16856:Int)+a<16856+e.start w ↔ a<e.start w by omega,
    show (16856:Int)+a-(16856+e.start w)=a-e.start w by omega,
    show (16856:Int)+e.start w-(16856+a)=e.start w-a by omega]

theorem stationary (q : Repeats f n p) :
    ∃e : Encoding,∀w,Ready (e.row w) f (input w) := by
  obtain ⟨a,d,l,_,g⟩ := recurring q
  refine ⟨here (install f a d l),fun w => ?_⟩
  rw [Ready,here.actual]
  exact g w

theorem position (x : Row) (k : Nat) :
    aperture x k 29=run x (194945*k+15977) 1640 ∧
    sampleAt x k=run x (194945*k+16075) 1733 := by
  have q := coordinates (machine x) k
  rw [machine,Fir.view_run,Fir.view_run,view,view] at q
  exact q

theorem trace (x : Row) (t : Nat) : run (machine x) t probe=run x t 0 := by
  rw [machine,Fir.view_run,view,probe]
  rfl

theorem editedTrace (x : Row) (k d j t : Nat) :
    edit (machine x) k d j t probe=veto x k d j t 0 := by
  change _=view (veto x k d j t) 16856 probe
  rw [veto,Willow.view_change,
    show (943:Int)+↑j-16856= -15913+↑j by omega]
  rfl

theorem Ready.fires (g : Ready x f i) (t : Nat) :
    Ivy.fires (run x) 0 t ↔ ∃k,t=anchor k+18 ∧ occupied x k := by
  have a := Aligned.detect g t
  simp only [Ivy.fires,trace] at a
  exact a

theorem Ready.changed (g : Ready x f i) (a : occupied x k) (s : Strike d j) (t : Nat) :
    Ivy.fires (veto x k d j) 0 t ↔ ∃u,t=anchor u+18 ∧ older (updated f 0 i k u)=true := by
  have c := Aligned.changed g (k:=k) a s t
  simp only [Ivy.fires,editedTrace] at c
  exact c

theorem Ready.removed (g : Ready x f i) (a : occupied x k) (s : Strike d j) :
    Ivy.fires (run x) 0 (anchor k+18) ∧ ¬Ivy.fires (veto x k d j) 0 (anchor k+18) := by
  have c := Aligned.removed g (k:=k) a s
  simp only [Ivy.fires,editedTrace,trace] at c
  exact c

end Rule30.HiddenTile.Ivy
