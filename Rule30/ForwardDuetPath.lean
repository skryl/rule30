import Rule30.ForwardDuetSuffix

/-!
A pair begins above the current contact on an even ray from the
source. Its left-going leg reaches the required anchor strictly
before the next possible strobe record. From then on the half-row
bit gives exactly the record test, through the entire wait.
-/
namespace Rule30.ForwardDuet
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel data budget)
open CTS (Program)
open ForwardDelay (view)
open ForwardPulse (rail side Sensor during)
open ForwardTandem (Cursor Film Aligned blank clear)

def Seat (L : Film) (a : Cursor) (x : Row) :=
  ∃ n, a.ray<rail (-2) n ∧ x=view (L a.time) 0 (rail (-2) n)

def drive (d : Nat) (x : Row) (k : Nat) : Sensor :=
  during ⟨x,.ready⟩ (budget d k)

def distance (a : Cursor) := (-2-a.ray).toNat

variable {p : Program} {L : Film} {a : Cursor} {x : Row} {s k t : Nat}

theorem scene (g : Aligned p L a s) (k : Nat) :
    frame (L a.time) (budget (data p).length k)=L (a.time+k) := by
  rw [g.now,g.future]
  exact (panel p).clock s k

theorem live (g : Aligned p L a s) : L a.time (-2)=true := by
  rw [g.now]
  have z := ((panel p).reset s 0).mpr (by simp)
  exact (((panel p).blank ..).mp z).1

theorem gap (g : Aligned p L a s) :
    HeadContact.Stops (L a.time) (-2) (distance a) := by
  have h := g.high
  obtain ⟨z,y,w⟩ := h
  rw [HeadContact.stops_iff (live g) (by unfold distance;omega),HeadContact.Clear,
    show -2-↑(distance a)=a.ray by unfold distance;omega]
  exact ⟨w,y⟩

theorem soon (g : Aligned p L a s)
    (u : budget (data p).length k≤distance a/2) :
    blank (L (a.time+k)) a.ray=false := by
  by_cases z : k=0
  · rw [z,Nat.add_zero]
    by_cases f : blank (L a.time) a.ray=true
    · have h := (clear ..).mp f _ (Int.le_refl _) g.high.1
      rw [g.high.2.1] at h;contradiction
    simp [f]
  obtain ⟨j,m,e⟩ := Ruler.decompose s g.positive
  apply g.before e _ (by omega)
  have h : distance a=(panel p).distance j := by
    have r := (panel p).geometry j
    have t : (panel p).source= -2 := rfl
    rw [distance,g.anchor e]
    omega
  rw [h] at u
  change (panel p).P*k≤_ at u
  by_cases v : 2^j≤k
  · have b := Nat.mul_le_mul_left (panel p).P v
    have := (panel p).promptly j
    omega
  omega

theorem parked (g : Aligned p L a s) (f : Seat L a x) (h : distance a/2<t) :
    during ⟨x,.ready⟩ t=
      ⟨view (L a.time) t (rail (-2) (distance a/2)),.held (decide (distance a%2=1))⟩ := by
  obtain ⟨n,u,rfl⟩ := f
  exact ForwardPulse.parked (live g) (gap g)
    (by unfold rail at u;unfold distance;omega) h

theorem selected (g : Aligned p L a s) :
    rail (-2) (distance a/2)+side (.held (decide (distance a%2=1)))=a.ray := by
  have z := g.high.1
  by_cases e : distance a%2=1
  · rw [decide_eq_true e];simp only [rail,side];unfold distance at *;omega
  rw [decide_eq_false e];simp only [rail,side];unfold distance at *;omega

theorem test (g : Aligned p L a s) (f : Seat L a x) (k : Nat) :
    signal (data p).length (drive (data p).length x k) ↔
      blank (L (a.time+k)) a.ray=true := by
  by_cases e : budget (data p).length k≤distance a/2
  · rw [soon g e]
    obtain ⟨n,u,rfl⟩ := f
    have h : 2*n<distance a := by unfold rail at u;unfold distance;omega
    rw [drive,ForwardPulse.flight (live g) (gap g) h e]
    split <;> simp [signal]
  rw [drive,parked g f (by omega)]
  simp only [signal,shift,selected g,scene g,g.future,marker]

theorem handoff {b : Cursor} (g : Aligned p L a s) (f : Seat L a x)
    (t : a.time+k=b.time) (r : b.ray<a.ray)
    (u : blank (L b.time) a.ray=true) :
    Seat L b (drive (data p).length x k).scene := by
  have h : distance a/2<budget (data p).length k := by
    by_cases z : budget (data p).length k≤distance a/2
    · have q := soon g z
      rw [t,u] at q;contradiction
    omega
  refine ⟨distance a/2,by have := g.high.1;unfold rail distance;omega,?_⟩
  rw [drive,parked g f h]
  funext i
  simp only [view,scene g,t,Ruler.origin]

end Rule30.ForwardDuet
