import Rule30.QueueVetoDistinctSeries

/-! A matched pair of unmounted and mounted experiments through
a freely chosen Tidepool date, including every interrupted tick. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)

def shift (D : Nat) := Pin.shift D 6
def edge (D u : Nat) := 6-(D:Int)+↑u

def TopEq (D u : Nat) (x y : Row) := ∀j≥edge D u,y (j+shift D)=x j

structure Match (z : Row) (D u : Nat) (x y : Row) : Prop where
  west : ∀j<edge D u,y (j+shift D)=run (Tidepool.install D z) u (j+shift D)
  east : TopEq D u x y
  prior : ∃v,run v u=y

variable {x y z : Row} {D u d k n : Nat} {a : Int}

theorem TopEq.flow (q : TopEq D u x y) (n : Nat) :
    TopEq D (u+n) (run x n) (run y n) := by
  induction n with
  | zero => exact q
  | succ n ih =>
    intro j h
    unfold edge at h
    rw [run,run,Rule30.step,Rule30.step,
      show j+shift D-1=j-1+shift D by omega,show j+shift D+1=j+1+shift D by omega,
      ih _ (by unfold edge;omega),ih _ (by unfold edge;omega),ih _ (by unfold edge;omega)]

theorem TopEq.touchAt (q : TopEq D u x y) (d : Nat) (a : Int) (v : Bool) :
    TopEq D (u+d) (touch x d a v) (touch y d (a+shift D) v) := by
  cases v
  · exact q.flow d
  intro j h
  rw [touch,touch,if_pos rfl,if_pos rfl,veto,veto,(q.flow d) j h]
  simp only [Int.add_left_inj]

namespace Match

theorem start (z : Row) (g : Tidepool.Opens D) :
    Match z D 0 (Tidepool.input z) (Tidepool.install D z) :=
  ⟨fun _ _ => rfl,fun j h => Tidepool.preserved z g 0 j (by unfold edge at h;omega),⟨_,rfl⟩⟩

theorem flow (q : Match z D u x y) (g : Tidepool.Opens D)
    (p : Pool x) (r : u%11=0) (l : u+n≤D) :
    Match z D (u+n) (run x n) (run y n) := by
  induction n with
  | zero => exact q
  | succ n ih =>
    have f := ih (by omega)
    have e : Tidepool.Opens (D-u) := by unfold Tidepool.Opens at *;omega
    have h (j : Int) (d : j≤edge D (u+n)+1) :
        run y n (j+shift D)=run (Tidepool.install D z) (u+n) (j+shift D) := by
      by_cases c : j<edge D (u+n)
      · exact f.west j c
      have v := Tidepool.past p (Tidepool.reset (Tidepool.pool z) u r) e n
        (by omega) j (by unfold edge at d;omega)
      rw [←run_add] at v
      rw [f.east j (by omega),v]
      exact (Tidepool.preserved z g _ j (by unfold edge at c;omega)).symm
    obtain ⟨w,w0⟩ := q.prior
    refine ⟨?_,q.east.flow _,w,by rw [run_add,w0]⟩
    intro j a
    unfold edge at a
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
      show j+shift D-1=j-1+shift D by omega,show j+shift D+1=j+1+shift D by omega,
      h _ (by unfold edge;omega),h _ (by unfold edge;omega),h _ (by unfold edge;omega)]

theorem intervene (q : Match z D u x y) (g : Tidepool.Opens D) (p : Pool x) (r : u%11=0)
    (l : u+(d+k)≤D) (j : 8+↑k≤a) (v : Bool) :
    Match z D (u+(d+k)) (run (touch x d a v) k) (run (touch y d (a+shift D) v) k) := by
  refine ⟨?_,?_,?_⟩
  · intro i h
    rw [Both.untouched y _ _ _ _ (by unfold edge at h;omega)]
    exact (q.flow g p r l).west _ h
  · rw [←Nat.add_assoc]
    exact (q.east.touchAt d a v).flow k
  obtain ⟨w,w0⟩ := q.prior
  refine ⟨Both.model w (u+d) (a+shift D) v,?_⟩
  rw [←Nat.add_assoc,run_add _ (u+d),Both.resume]
  unfold touch veto
  simp only [run_add w u,w0]

theorem series (q : Match z D u x y) (g : Tidepool.Opens D) (p : Pool x)
    (r : u%11=0) (l : u+n≤D) (ss : List Shot) :
    Match z D (u+n) (Series.movie 0 ss x n) (Series.movie (shift D) ss y n) := by
  induction ss generalizing x y u n with
  | nil => exact q.flow g p r l
  | cons s ss ih =>
    have b := s.remote
    rw [Series.movie,Series.movie]
    by_cases h : n<s.span
    · rw [if_pos h,if_pos h,Shot.atTime,Shot.atTime]
      by_cases e : n<s.wait
      · rw [if_pos e,if_pos e]
        exact q.flow g p r l
      rw [if_neg e,if_neg e,Int.add_zero]
      have f : s.wait+(n-s.wait)=n := by omega
      have z := q.intervene (d:=s.wait) (k:=n-s.wait) (a:=s.site) g p r
        (by omega) (by unfold Shot.span at h;omega) s.flip
      rwa [f] at z
    rw [if_neg h,if_neg h]
    have h0 : Match z D (u+s.span) (s.after x 0) (s.after y (shift D)) := by
      rw [Shot.after,Shot.after,Int.add_zero,Shot.span]
      exact q.intervene g p r (by unfold Shot.span at h;omega) (by omega) s.flip
    have f : s.span%11=0 := s.aligned
    have w := ih (n:=n-s.span) h0 (s.reset p) (by omega) (by omega)
    rwa [show u+s.span+(n-s.span)=u+n by omega] at w

end Match

end Rule30.QueueVeto.Distinct
