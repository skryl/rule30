import Rule30.ForwardLoomEchoGap

/-! Outrunning the western wave by one tick per 13 cells. From any
late cut, all sufficiently distant stations are quiet at the probe.
The last successful probe is forced, regardless of the wake. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Age
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def place (m : Nat) : Int := 2-13*↑m

def low (x : Row) (m t : Nat) :=
  run x t (place m)=false ∧ run x (t+1) (place m)=false

def Wave (x : Row) (L : Nat) :=
  ∀ m,low x m (L+26*m) ∧ ∀ j<L+26*m,¬low x m j

def Silent (x : Row) := ∀ m t,¬low x m t

variable {x : Row} {n L t m : Nat}

theorem wave (a : Armed x (site n)) (e : first x (L+2)) : Wave x L :=
  ForwardLoom.Echo.stations a e

theorem silent (a : Armed x (site n)) (q : ¬rings x) : Silent x := by
  intro j u h
  have l : place j<site n := by unfold place site; omega
  have e := Column.uninterrupted (z:=47+39*↑u-site n-13*↑j)
    (by unfold site; omega)
  rw [low,ForwardLoom.Echo.idle a q _ l,ForwardLoom.Echo.idle a q _ l] at h
  unfold Column.idle at e
  rw [show 47+39*↑u-site n-13*↑j+2=47+39*↑u+(place j-site n) by unfold place; omega,
      show 47+39*↑u-site n-13*↑j+39+2=
        47+39*↑(u+1:Nat)+(place j-site n) by unfold place; omega,
      h.1,h.2] at e
  simp at e

theorem Wave.late (w : Wave x L) (h : t≤L) : Wave (run x t) (L-t) := by
  intro j
  have atTime (u : Nat) : low (run x t) j u ↔ low x j (t+u) := by
    simp only [low,←run_add,Nat.add_assoc]
  rw [atTime,show t+(L-t+26*j)=L+26*j by omega]
  exact ⟨(w j).1,fun i b e => (w j).2 _ (by omega) ((atTime i).mp e)⟩

/-- At most one site of westward motion per tick. Each interval
starts with a stop, then walks thirteen steps. -/
def head (u : Nat) : Int := place (u/25) - ↑(u%25-12:Nat)

theorem pace (u : Nat) : head (u+1)=head u ∨ head (u+1)=head u-1 := by
  unfold head place; omega

theorem cycle (u : Nat) : head (u+25)=head u-13 := by
  unfold head place; omega

def path (x : Row) (t u : Nat) := run x (t+u) (head u)

def hit (s : Nat → Bool) (m : Nat) :=
  s (25*m)=false ∧ s (25*m+1)=false

theorem sampling : hit (path x t) m ↔ low x m (t+25*m) := by
  unfold hit path low
  rw [show head (25*m)=place m by unfold head place; omega,
      show head (25*m+1)=place m by unfold head place; omega,Nat.add_assoc]

theorem Silent.miss (q : Silent x) (t m : Nat) : ¬hit (path x t) m :=
  fun e => q _ _ (sampling.mp e)

theorem Wave.before (w : Wave x L) (b : t<L+m) : ¬hit (path x t) m :=
  fun e => (w m).2 _ (by omega) (sampling.mp e)

theorem Wave.last (w : Wave x L) (e : L≤t) :
    hit (path x t) (t-L) ∧ ∀ j>t-L,¬hit (path x t) j := by
  refine ⟨sampling.mpr ?_,fun _ a => w.before (by omega)⟩
  rw [show t+25*(t-L)=L+26*(t-L) by omega]
  exact (w _).1

theorem Wave.unique (w : Wave x L) :
    (hit (path x t) m ∧ ∀ j>m,¬hit (path x t) j) ↔ t=L+m := by
  constructor
  · rintro ⟨h,f⟩
    have a : L+m≤t := Nat.le_of_not_gt (fun b => w.before b h)
    apply Classical.byContradiction
    intro y
    exact f _ (by omega) (w.last (show L≤t by omega)).1
  intro r
  simpa only [show t-L=m by omega] using w.last (show L≤t by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Age
