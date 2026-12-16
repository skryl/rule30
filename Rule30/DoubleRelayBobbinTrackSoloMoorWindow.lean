import Rule30.DoubleRelayBobbinTrackSoloMoorHear

/-! The first high is unknown and varies with the actual data on a common western edge. A common width and service bound can make any finite prefix post-emission. The same functional listener operates at every later command. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

open Locator.Probe (beginAt begin_iff)
open Drift (pad change)

def release (p : CTS.Program) (u w : Word) := wait p (delay u w)
def arrival (p : CTS.Program) (u w : Word) (n : Nat) := release p u w+data p n

variable {p : CTS.Program} {s i B h m : Nat} {u w : Word} {D : Column} {f : End.Code}
local notation "T" => release p u w
local notation "Y" => board p u w
local notation "X" => column (run Y s)

theorem armed (l : s≤T) :
    beginAt X (T-s)=true ∧ (fun j => (X) (T-s+j))=seen p (delay u w) w := by
  have z := Drift.armed (p:=p) (d:=delay u w) (w:=w) (s:=Queue.stamp p w+s)
    (Nat.add_le_add_left l _)
  rw [run_add,Drift.planted,Drift.release,Nat.add_sub_add_left] at z
  exact z

/-- With one common western coordinate, both the first high and
the end of the entirely quiet prefix vary with the actual input. -/
theorem silence (p : CTS.Program) (b : Fits u w) :
    release p u w+2*((Queue.panel p).P*Queue.body w)=(Queue.panel p).P*pack u := by
  rw [release,wait,Nat.mul_left_comm 2,←Nat.mul_add,delay,Nat.sub_add_cancel b]

theorem room (p : CTS.Program) (u : Word) (h : Nat) (l : w.length≤m) :
    Fits (pad p m h u) w ∧ far p m h≤release p (pad p m h u) w := by
  let a := 3*h+3*(m+h*largest p)
  let t := u++List.replicate (h+(m+h*largest p)+1) false
  have k := Nat.le_trans (Nat.pow_le_pow_right (show 0<2 by decide)
    (show a+3≤3*t.length by simp only [t,a,List.length_append,List.length_replicate];omega))
    (Drift.tall t)
  rw [Nat.pow_add] at k
  have y := Nat.lt_of_lt_of_le (Queue.bounded w)
    (Nat.pow_le_pow_right (show 0<2 by decide) (show 3*w.length≤a by unfold a;omega))
  have b := Nat.pow_le_pow_right (show 0<2 by decide) (show 3*h≤a by unfold a;omega)
  have z := Nat.two_pow_pos a
  constructor
  · change 2*Queue.body w≤pack (t++[true])
    omega
  rw [far,Retry.Sparse.delay,release,wait,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  change 2^a+1+2^(3*h)*3≤pack (t++[true])-2*Queue.body w
  omega

theorem delivered (u : Word) (l : w.length≤m) (k : i≤h) :
    emission p w i .head < arrival p (pad p m h u) w i := by
  rw [arrival,release,Drift.spread]
  exact in_time p _ w i .head l k (Nat.le_trans (room p u h l).2 (Nat.le_add_right ..))

theorem source (p : CTS.Program) (u w : Word) (i : Nat) :
    let e := emission p w i .head
    let k := arrival p u w i
    run (board p u w) e (↑e-↑k)=false ↔ (Retry.tape p w i).head?=some true := by
  have v := Drift.source p (delay u w) w i
  dsimp only [Drift.sent,Drift.arrives,Drift.release] at v
  rw [run_add,Drift.planted,
    show (↑(Queue.stamp p w+emission p w i .head:Nat):Int)-
      ↑(Queue.stamp p w+wait p (delay u w)+data p i:Nat)=
        ↑(emission p w i .head)-↑(arrival p u w i) by unfold arrival release;omega] at v
  exact v

theorem cut (b : Fits u w) (a : f.accept w) (live : ∀n,Retry.tape p w n≠[])
    (l : w.length≤i) (g : s≤T) (v : ∀j<T-s+data p i,D j=(X) j)
    (e : D (T-s+data p i)≠(X) (T-s+data p i)) (B : Nat) :
    hear p f D B=true ↔ B<T-s+data p i ∧ hear p f X B=true := by
  by_cases k : B<T-s+data p i
  · rw [causal (C:=D) (D:=X) (B:=B) (fun j z => v j (by omega)),and_iff_right k]
  obtain ⟨m,o⟩ := armed g
  have j : T-s<T-s+data p i :=
    Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt (bound p (east p) i).1)
  have m' : beginAt D (T-s)=true := by
    have q := begin_iff.mp m
    rw [begin_iff,v _ j]
    exact ⟨q.1,fun z x => (v z (Nat.lt_trans x j)).trans (q.2 z x)⟩
  refine ⟨?_,fun r => False.elim (k r.1)⟩
  intro z
  obtain ⟨n,t,y⟩ := (reload m').mp z
  have r : i≤n := by
    by_cases q : n<i
    · have w : data p n<data p i := later p (east p) q
      omega
    omega
  have x := reject (D:=fun j => D (T-s+j)) b a live l
    (fun j k => (v _ (Nat.add_lt_add_left k _)).trans (congrFun o j))
    (fun q => e (q.trans (congrFun o _).symm)) r
  exact False.elim (Bool.false_ne_true (x.symm.trans y))

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo
