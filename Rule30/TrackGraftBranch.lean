import Rule30.TrackGraftPorts

/-! The five disjoint records from one original pair. An arbitrary
first letter disappears. A one in the second position regenerates
the complete pair 01. A zero instead follows its deletion pulse. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open TrackBrake (clock stop)
set_option Elab.async false
set_option maxHeartbeats 1500000

def tickAt (k : Nat) (y : Bool) := clock (2*k+y.toNat)
def live (a b : Bool) (first retained : Bool) : Nat → Bool
  | 0 => (!a) && first
  | 1 => a && first
  | 2 => b && !first
  | 3 => (!b) && retained
  | _ => b

def opened (d i k : Nat) (p : Pair) := live p.1 p.2 (decide (k=0)) (decide (k≤width d i))
def part (d i k : Nat) (p : Pair) : Word :=
  if k=0 then [p.1,p.2] else if p.2 then [false,true] else if k≤width d i then [false] else []

variable {d i k : Nat} {w : Data} {p : Pair} {y : Bool}

private theorem ordinary {x : Row} {z : Int} {b : Bool} {h : Nat}
    (e : TrackBrake.Zone x z (stop d) b h) (l : tickAt k y≤stop d) :
    spot x z (tickAt k y) 3=(b && decide (k≤h)) ∧
    (y=true → spot x z (tickAt k y) 39=(b && decide (k≤h))) := by
  have r := e.observe (k:=2*k+y.toNat) l
  cases y <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero,TrackBrake.watch,
    TrackBrake.record,TrackBrake.pulse,TrackBrake.phase,Prod.mk.injEq,
    show 2*k≤2*h+1 ↔ k≤h by omega,show 2*k+1≤2*h+1 ↔ k≤h by omega,
    show (2*k+1)%2=1 by omega,decide_true,Bool.and_true] at r
  · exact ⟨r.1,by intro;contradiction⟩
  exact ⟨r.1,fun _ => r.2.2⟩

private theorem permanent {x : Row} {z : Int} {b : Bool}
    (e : Window x z (stop d) b) (l : tickAt k y≤stop d) :
    spot x z (tickAt k y) (if y then 138 else 46)=(b && !decide (k=0)) ∧
    spot x z (tickAt k y) (if y then 3 else 0)=b ∧
    spot x z (tickAt k y) 0=b := by
  have h := panels b k
  have m : decide (0<k)=(!decide (k=0)) := by cases k <;> simp
  cases y
  · have u := e.bit (k:=2*k) l
    exact ⟨(u 46 (by decide)).trans (h.2.1.trans (by rw [m])),
      (u 0 (by decide)).trans h.1,(u 0 (by decide)).trans h.1⟩
  have u := e.bit (k:=2*k+1) l
  exact ⟨(u 138 (by decide)).trans (h.2.2.2.2.trans (by rw [m])),
    (u 3 (by decide)).trans h.2.2.2.1,(u 0 (by decide)).trans h.2.2.1⟩

theorem patch (e : w[i]?=some p) (l : tickAt k y≤stop d) (j : Fin 5) :
    read (load d w) d (tickAt k y) i y j.val=
      if opened d i k p j.val then code y (high j.val) else TrackBrake.blank (size y j.val) := by
  obtain ⟨u,v,r,g,_⟩ := locations d e
  have a := ordinary u l
  have b := ordinary v l
  have c := ordinary r l
  have f := permanent g l
  simp only [Nat.le_zero] at a b
  have q : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by omega
  apply display e l
  · rcases q with h|h|h|h|h <;> rw [h]
    · exact a.1
    · exact b.1
    · exact f.1
    · exact c.1
    exact f.2.1
  intro t hh
  rcases q with h|h|h|h|h <;> rw [h] at hh ⊢
  · contradiction
  · exact b.2 t
  · contradiction
  · contradiction
  exact f.2.2

private theorem packed (a b first retained y : Bool) (p : first=true → retained=true) :
    (List.range 5).flatMap (fun j =>
      if live a b first retained j then code y (high j) else [])=
    (if first then [a,b] else if b then [false,true] else if retained then [false] else []).flatMap
      (code y) := by
  cases first <;> cases retained <;> cases a <;> cases b <;> first | rfl | contradiction | simp_all

theorem component (e : w[i]?=some p) (l : tickAt k y≤stop d) :
    board (load d w) d (tickAt k y) i y=(part d i k p).flatMap (code y) := by
  have h := packed p.1 p.2 (decide (k=0)) (decide (k≤width d i)) y (by simp;omega)
  simp only [decide_eq_true_eq] at h
  rw [board,part,←h]
  rw [List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro j u
  rw [patch e l ⟨j,List.mem_range.mp u⟩,trim y _ ⟨j,List.mem_range.mp u⟩]
  rfl

end Rule30.TrackGraft
