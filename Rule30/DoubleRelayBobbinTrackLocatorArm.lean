import Rule30.DoubleRelayBobbinTrackLocatorSparse

/-! An unknown amount of preparation can precede the one-column recording. The first high is both the origin marker and the easternmost active site of the prepared Queue. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

namespace Probe
open Queue.Diagonal (column Column)

def seed (p : CTS.Program) (w : Word) : Row :=
  place (core p) (-↑(east p)-↑(Queue.stamp p w))

/-- The first one at the same site enables all later data queries.
Only the duration of the available recording is used. -/
def beginAt (C : Column) (r : Nat) :=
  C r && !(List.range r).any C

def hear (p : CTS.Program) (C : Column) (B : Nat) : Bool :=
  (List.range (B+1)).any fun r =>
    beginAt C r && ring p (east p) (fun i => C (r+i)) (B-r)

variable {p : CTS.Program} {w : Word} {s r B : Nat} {C D : Column}

theorem check :
    hear p C B=true ↔ ∃r≤B,beginAt C r=true ∧
      ring p (east p) (fun i => C (r+i)) (B-r)=true := by
  simp [hear,Nat.lt_succ_iff]

theorem begin_iff :
    beginAt C r=true ↔ C r=true ∧ ∀i<r,C i=false := by
  simp [beginAt]

theorem local_iff (h : ∀i≤B,C i=D i) : hear p C B=hear p D B := by
  apply Bool.eq_iff_iff.mpr
  rw [check,check]
  apply exists_congr
  intro r
  apply and_congr_right
  intro l
  rw [begin_iff,begin_iff,h r l,past (p:=p) (g:=east p) (t:=B-r)
    (C:=fun i => C (r+i)) (D:=fun i => D (r+i)) (fun i j => h _ (by omega))]
  exact and_congr_left' (and_congr_right' (forall_congr' fun i =>
    forall_congr' fun j => by rw [h i (by omega)]))

theorem edge (p : CTS.Program) (w : Word) (t : Nat) :
    Origin.Tip (run (seed p w) t) (-↑(Queue.stamp p w)+↑t) := by
  apply Origin.Tip.next
  have e : Queue.stop p=↑(east p) := by simp [east,Queue.stop]
  constructor
  · rw [seed,place,show -(↑(Queue.stamp p w):Int)-
        (-↑(east p)-↑(Queue.stamp p w))=Queue.stop p by omega]
    exact (Origin.right p).1
  intro i h
  exact (Origin.right p).2 _ (by omega)

theorem armed (h : s≤Queue.stamp p w) :
    beginAt (column (run (seed p w) s)) r=true ↔ s+r=Queue.stamp p w := by
  rw [begin_iff]
  simp only [column,←run_add]
  constructor
  · rintro ⟨z,a⟩
    rcases Nat.lt_trichotomy (s+r) (Queue.stamp p w) with m|m|m
    · rw [(edge p w _).2 _ (by omega)] at z
      contradiction
    · exact m
    have u := a (Queue.stamp p w-s) (by omega)
    rw [Nat.add_sub_of_le h,←show -(↑(Queue.stamp p w):Int)+↑(Queue.stamp p w)=0 by omega,
      (edge ..).1] at u
    contradiction
  intro z
  constructor
  · have a := (edge p w (s+r)).1
    rwa [show -(↑(Queue.stamp p w):Int)+↑(s+r:Nat)=0 by omega] at a
  exact fun i l => (edge p w (s+i)).2 _ (by omega)

theorem arrived (p : CTS.Program) (w : Word) :
    run (seed p w) (Queue.stamp p w)=field p (east p) w := by
  rw [seed,Origin.evolve,field,shot_eq]
  funext i
  rw [place,place,shot,Ruler.frame]
  congr 1
  omega

theorem release (h : s≤Queue.stamp p w) :
    hear p (column (run (seed p w) s)) B=true ↔
    Queue.stamp p w≤s+B ∧
      ring p (east p) (column (field p (east p) w)) (s+B-Queue.stamp p w)=true := by
  have e (r : Nat) (a : s+r=Queue.stamp p w) :
      (fun i => column (run (seed p w) s) (r+i))=column (field p (east p) w) := by
    funext i
    rw [column,←run_add,←Nat.add_assoc,a,run_add,arrived]
    rfl
  rw [check]
  constructor
  · rintro ⟨j,l,g,f⟩
    have u := (armed h).mp g
    rw [e j u,show B-j=s+B-Queue.stamp p w by omega] at f
    exact ⟨by omega,f⟩
  rintro ⟨l,f⟩
  have y := Nat.add_sub_of_le h
  refine ⟨_,show Queue.stamp p w-s≤B by omega,(armed h).mpr y,?_⟩
  rwa [e _ y,show B-(Queue.stamp p w-s)=s+B-Queue.stamp p w by omega]

end Probe

end Rule30.DoubleRelay.Bobbin.Track.Locator
