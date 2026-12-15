import Rule30.ForwardJoinTime

/-!
A pointwise version of the test. At one physical site both probe
labels must be present and the ordinary Rule 30 cell must be zero.
Read and write coordinates are interpreted on the original orbit.
-/
namespace Rule30.ForwardJoin
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (budget data panel launch code)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast start)
open ForwardRhythm (Read Hit)
open ForwardLocal (now)
open ForwardDelay (view)
open ForwardWitness (bits walk finish)
open ForwardPulse (rail)

def Real (d : Nat) (x : Row) (a : Desk) :=
  a.scene=view x (now d a) (rail (-2) a.lag)

def mark (r i : Int) := decide (r=i)

def joint (x : Row) (t : Nat) (a b : Int) :=
  ∃ i, mark a i=true ∧ mark b i=true ∧ run x t i=false

variable {p : Program} {d u t h : Nat} {i : Int} {x : Row} {a : Desk} {e : Hit}

theorem local_iff (x : Row) (t : Nat) (r s : Int) :
    signal r s (run x t r) ↔ joint x t r s := by
  unfold signal joint
  simp only [mark,decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,k⟩
    exact ⟨_,rfl,rfl,k⟩
  rintro ⟨_,rfl,u,k⟩
  exact ⟨u.symm,k⟩

theorem origin (p : Program) (w : Word) {a : Desk}
    (h : ForwardRhythm.Ready p (launch 0 w) a) :
    Real (data p).length ((code p).row w) a := by
  obtain ⟨_,_,_,k⟩ := h
  have r : frame ((code p).row w) (budget (data p).length a.time)=
      (panel p).stream (launch 0 w+a.time) := by
    rw [Queue.encoded]
    exact (panel p).clock _ _
  unfold Real
  rw [k]
  funext j
  rw [view,view,now,Ruler.add,r]
  rfl

theorem source (d : Nat) (x : Row) : Real d x (start d x) := by
  simp [Real,start,ForwardDuet.entry,now,rail]

theorem Real.port (g : Real d x a) (v : Read d a i e) : Real d x e.port.pose := by
  have z := v.1.2.count
  rw [Real,ForwardWitness.seek v.1.2,g,ForwardDelay.move]
  rw [show e.port.pose.lag-a.lag=walk a e from rfl,arrival v]
  rw [show rail (-2) a.lag+ -2*↑(walk a e)=rail (-2) e.port.pose.lag by
    unfold rail walk;omega]

theorem Real.coast (g : Real d x a) (l : a.time≤u) :
    Real d x (coast d a u) := by
  have m := ForwardDuet.times d a.time (u-a.time)
  rw [Nat.add_sub_of_le l] at m
  unfold Real at g
  simp only [Real,ForwardBounce.coast,now,g,ForwardDelay.along]
  rw [show budget d a.time+a.lag+budget d (u-a.time)=budget d u+a.lag by omega]

theorem Real.out (g : Real d x a) (v : Read d a i e) : Real d x (e.out d) :=
  (g.port v).coast (Nat.le_add_right ..)

theorem Real.follow (g : Real d x a) {t : Nat} (h : now d a≤t) :
    frame a.scene (t-now d a) 0=run x t (site t a.lag) := by
  rw [g,ForwardDelay.along,Nat.add_sub_of_le h,ForwardDelay.here,frame,
    show rail (-2) a.lag+(t:Int)=site t a.lag by unfold rail site;omega]

theorem Real.read (g : Real d x a) (v : Read d a i e) (t : Nat) :
    (bits a e t).2=run x (now d a+t) (site (now d a+t) (swept a e t)) := by
  have u := v.1.2.count
  rw [bits]
  split
  · rename_i l
    simp only [ForwardBeat.raw,Ruler.origin]
    rw [g,ForwardDelay.move,ForwardDelay.here,frame]
    unfold site rail swept walk at *
    congr 1
    omega
  rename_i k
  have l := arrival v
  have f := (g.port v).follow (show now d e.port.pose≤now d a+t by omega)
  rw [show now d a+t-now d e.port.pose=t-walk a e by omega] at f
  rw [show swept a e t=e.port.pose.lag by unfold swept walk at *;omega]
  exact f

theorem Real.localRead (g : Real d x a) (v : Read d a i e) (h : Nat) :
    Scan d a e h ↔ ∃ t, t≤finish d a e ∧
      joint x (now d a+t) (site (now d a+t) (swept a e t)) (site (now d a+t) h) := by
  simp only [Scan,cross,g.read v,local_iff]

theorem Real.localWrite (g : Real d x a) (v : now d a≤t) (h : Nat) :
    cross t a.lag h (frame a.scene (t-now d a) 0) ↔
      joint x t (site t a.lag) (site t h) := by
  rw [cross,g.follow v,local_iff]

end Rule30.ForwardJoin
