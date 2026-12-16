import Rule30.CouplerTriadFront

/-! A single high at one fixed aperture and a temporal 010 at
a separate fixed site are equivalent. Neither test needs an
upper bound on the waiting time. -/
namespace Rule30.Coupler.Triad
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge Field field locate)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

open QueueVeto.FuseTrack.Phase (heard)

def High (x : Row) (a : Int) (k : Nat) := run x (11*k+6) (a-1)=true
def FirstHigh (x : Row) (a : Int) (k : Nat) := High x a k ∧ ∀m<k,¬High x a m

variable {x : Row} {a i : Int} {k : Nat}

theorem check (h : Ready (run x (11*k)) a) : High x a k ↔ ¬Clear (run x (11*k)) a := by
  rw [High,run_add];exact sample h

theorem before (h : Ready x a) (w : ∀m<k,¬High x a m) : Ready (run x (11*k)) a := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    have g := ih (fun m l => w m (by omega))
    rw [Nat.mul_succ,run_add]
    exact rearm g (Classical.byContradiction fun c => w k (by omega) ((check g).mpr c))

theorem firstHigh (h : ∃k,High x a k) : ∃k,FirstHigh x a k := by
  obtain ⟨k,v⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases y : ∃j,j<k ∧ High x a j
    · obtain ⟨j,l,z⟩ := y
      exact ih j l z
    exact ⟨k,v,fun j l z => y ⟨j,l,z⟩⟩

theorem quiet (h : Ready x a) (w : ∀m,¬High x a m) (t : Nat) (s : i<a) :
    run x t i=bit (86-a+39*↑t+i) := by
  have g := before h (k:=t/11) (fun m _ => w m)
  have c : Clear (run x (11*(t/11))) a :=
    Classical.byContradiction fun y => w _ ((check g).mpr y)
  have r := (carry g c (t:=t%11) (by omega)).1 i s
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at r
  rw [r];apply same;omega

theorem timed (h : Ready x a) (s : i+15≤a) (l : (86-a+i)%13=1) (e : FirstHigh x a k) :
    ∃t : Nat,↑t=11*↑k+2*(a-i)+4 ∧ First x i t ∧ live (run x t) i := by
  have g := before h e.2
  have v := (check g).mp e.1
  obtain ⟨b,u,f⟩ := initial h v (by omega)
  obtain ⟨d,y,_,r,m⟩ := commit (q:=86-a+39*↑(11*k:Nat)) g v (by omega)
  obtain ⟨t,z,w⟩ := TrackFront.timed f (by omega) l r (by omega) (by omega)
  exact ⟨t,by omega,w⟩

theorem occurs (h : Ready x a) (s : i+15≤a) (l : (86-a+i)%13=1) :
    heard x i ↔ ∃k,High x a k := by
  constructor
  · rintro ⟨t,e⟩
    apply Classical.byContradiction
    intro g
    exact absent l (fun j _ => quiet h (fun m y => g ⟨m,y⟩) j (by omega)) e
  intro e
  obtain ⟨k,v⟩ := firstHigh e
  obtain ⟨t,_,b,_⟩ := timed h s l v
  exact ⟨t,b.1⟩

end Rule30.Coupler.Triad
