import Rule30.MovingReelMarchDriveRun

/-!
A certified finite trace has a fixed western exterior as soon as the
last command returns to the phase-252 wall. For a repeating program,
two matching western returns suffice to prove spatial periodicity.
The data record need not return to the same state.
-/
namespace Rule30.MovingReel.March.Drive
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Rotor.Front.Pair.Compass.Queue.Flare (bit Base same)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

variable {p : Program} {x z : Row} {n d : Nat} {u : Nat → Nat} {w : List Command}

def Trace (p : Program) (u : Nat → Nat) (n : Nat) :=
  ∀i<n,∃c,p i=some c ∧ Good c (u i) (u (i+1))

theorem execute (a : West z p) (b : word z 0 13=u 0) (h : Trace p u n) :
    West (station z n) (skip p n) ∧ word (station z n) 0 13=u n := by
  induction n with
  | zero =>
    rw [station,Nat.mul_zero,run,show position 0=0 by decide,
      show view z 0=z by funext j;simp [view],show skip p 0=p by funext j;simp [skip]]
    exact ⟨a,b⟩
  | succ n ih =>
    obtain ⟨c,f,g⟩ := h n (by omega)
    have r := ih (fun i l=>h i (by omega))
    have e : skip p n 0=some c := by rw [skip,Nat.add_zero,f]
    rw [nextStation,←chain]
    exact runOnce e r.1 r.2 g

theorem startup (b : word x 0 13=u 0) (h : Trace p u n) :
    West (station (boot p x) n) (skip p n) ∧ word (station (boot p x) n) 0 13=u n :=
  execute (loaded p x) ((startData ..).trans b) h

theorem exhausted (e : West (station z w.length) (skip (finite w) w.length)) :
    Base (run z (26*w.length)) (position w.length) 252 := by
  intro j l
  have h := e (j-position w.length) (by omega)
  rw [station,view,show position w.length+(j-position w.length)=j by omega,
    field,if_pos (by simp [skip,finite]),stop] at h
  exact h

theorem fixed (e : West (station z w.length) (skip (finite w) w.length))
    (j : Int) (h : j< -845*↑w.length) : z j=bit (252+j) := by
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past (exhausted e) j
    (by unfold position;omega)]
  apply same
  unfold position;omega

theorem atEdge (h : West (station z n) (skip p n)) (i : Int) (l : i< -39*↑n) :
    right z (26*n) i=field (skip p n) (i+39*↑n) := by
  have e := h (i+39*↑n) (by omega)
  rw [station,view,show position n+(i+39*↑n)=i+↑(26*n:Nat) by unfold position;omega] at e
  exact e

theorem periodic (e : Period p n d)
    (lo : West (station z n) (skip p n)) (hi : West (station z (n+d)) (skip p (n+d))) :
    ∃s r : Nat,0<r ∧ s+r≤2^(52*(n+d)) ∧
      ∀j,j≤(-1:Int)-39*↑(n+d:Nat)-s → z (j-r)=z j := by
  have pos := e.1
  have h := determines (r:=z) (a:= -1-39*↑(n+d:Nat)) (d:=39*d)
    (s:=26*n) (t:=26*(n+d)) (by omega) (by omega) (by
      intro i l
      rw [atEdge hi i (by omega),atEdge lo _ (by omega),e.2]
      congr 1;omega)
  obtain ⟨s,r,f,g,m⟩ := h.repeats
  rw [show 2*(26*(n+d))=52*(n+d) by omega] at g
  exact ⟨s,r,f,g,m⟩

theorem common (e : Period p n d)
    (lo : West (station (boot p x) n) (skip p n))
    (hi : West (station (boot p x) (n+d)) (skip p (n+d))) :
    ∃s r : Nat,0<r ∧ s+r≤2^(52*(n+d)) ∧
      ∀y j,j≤(-1:Int)-39*↑(n+d:Nat)-s → boot p y (j-r)=boot p y j := by
  obtain ⟨s,r,f,g,m⟩ := periodic e lo hi
  refine ⟨s,r,f,g,fun y j l=>?_⟩
  have q := m j l
  rw [boot,boot,if_pos (by omega),if_pos (by omega)] at q
  rw [boot,boot,if_pos (by omega),if_pos (by omega)]
  exact q

end Rule30.MovingReel.March.Drive
