import Rule30.CouplerTriadGuard

/-! All seven input changes at a remote station produce the
same late voltage at the fixed station. The diagnostic uses
that single late cell. Its veto permits further attempts. -/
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

variable {x : Row} {a i : Int} {n k : Nat}

theorem input (h : Ready x (upper a n)) (c : ¬Clear x (upper a n)) :
    FirstHigh x (upper a n) 0 :=
  ⟨(check (by simpa [run] using h)).mpr (by simpa [run] using c),fun _ l => by omega⟩

theorem fired (h : Ready x (upper a n)) (c : ¬Clear x (upper a n)) (l : 0<n) :
    FirstHigh x a (26*n) ∧ word (run x (286*n)) a 3=0 := by
  have e := input h c
  rw [show 286*n=11*(0+26*n) by omega]
  exact ⟨by simpa using reaches h e,normalized h l e⟩

theorem sensor (h : Ready x (upper a n)) (w : Covered x (upper a n))
    (s : i+15≤a) (l : (86-a+i)%13=1) :
    heard x i ↔ ¬Clear x (upper a n) := by
  rw [occurs h (by unfold upper;omega) (by unfold upper;omega)]
  exact ⟨fun ⟨k,y⟩ c => silent h c w k y,fun c => ⟨0,(input h c).1⟩⟩

def veto (x : Row) (a : Int) := fun i => if i=a+2 then true else x i

theorem edited (h : Ready x a) (g : word x a 3=0) : Ready (veto x a) a ∧ Clear (veto x a) a := by
  have p : x a=false := by
    have z := word_bit x a (show 0<3 by decide)
    rw [g] at z;simpa using z.symm
  have q : x (a+1)=false := by
    have z := word_bit x a (show 1<3 by decide)
    rw [g] at z;simpa using z.symm
  constructor
  · intro i e
    rw [veto,if_neg (by omega),h i e]
  simp only [Clear,word,veto,show a+1+1=a+2 by omega,
    if_neg (show a≠a+2 by omega),if_neg (show a+1≠a+2 by omega),if_pos rfl,p,q]
  rfl

theorem inhibited (h : Ready x a) (g : word x a 3=0)
    (s : i+15≤a) (l : (86-a+i)%13=1) (t : Nat) (b : ↑t<2*(a-i)+15) :
    ¬pulse (veto x a) i t := by
  obtain ⟨r,z⟩ := edited h g
  by_cases e : ∃k,High (veto x a) a k
  · obtain ⟨k,f⟩ := firstHigh e
    have p : k≠0 := by
      intro d;subst k
      have y := (check (x:=veto x a) (k:=0) (by simpa [run] using r)).mp f.1
      exact y (by simpa [run] using z)
    obtain ⟨u,v,q,_⟩ := timed r s l f
    exact q.2 _ (by omega)
  exact absent l (fun j _ => quiet r (fun m y => e ⟨m,y⟩) j (by omega))

theorem cancelled (h : Ready x (upper a n)) (l : 0<n)
    (e : FirstHigh x (upper a n) k) (s : i+15≤a) (b : (86-a+i)%13=1)
    (t : Nat) (r : ↑t<2*(a-i)+15) :
    ¬pulse (veto (run x (11*(k+26*n))) a) i t :=
  inhibited (before (lower h) (reaches h e).2) (normalized h l e) s b t r

end Rule30.Coupler.Triad
