import Rule30.ForwardLoomRejoinWrite

/-! Any number of nonreporting frames can follow the return.
The list of earlier 0001 records includes the original stored bit. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

inductive Trail (b : Bool) : Word → Bool → Nat → Prop
  | start : Trail b [] (!b) b.toNat
  | snoc {u q n c} (h : Trail b u q n) (e : Seam.hit q c=false) :
      Trail b (u++[c]) (turn q c) (n+c.toNat)

variable {b : Bool} {u : Word} {q : Bool} {n : Nat} (h : Trail b u q n)
include h

theorem Trail.admitted : Prefix (lead b++u) q n := by
  induction h with
  | start => rw [List.append_nil];exact prefixPhase _
  | snoc _ e ih => rw [←List.append_assoc];exact ih.snoc e

theorem Trail.resume {x : Nat} (g : Holds x (!(!b))) :
    ∃y,Holds y (!q) ∧ ∀v,Gap (machine (u++v) x) (20*u.length) (machine v y) := by
  induction h with
  | start => exact ⟨x,g,fun _ => Gap.refl _⟩
  | @snoc u q n c h e ih =>
    obtain ⟨y,d,r⟩ := ih
    obtain ⟨z,f,t⟩ := update d e
    refine ⟨z,f,fun v => ?_⟩
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,Nat.mul_succ]
    exact (r _).trans (t v)

def tagTime (b : Bool) (u v : Word) (n : Nat) := age (raw b (u++v)) (lead b++u) n
def time (u : Word) := 1758+20*u.length

theorem Trail.arrive (v : Word) :
    after (source b (u++v)) (tagTime b u v n)=entry q v n ∧
    ∃y,Holds y (!q) ∧ run (input b (u++v)) (time u)=machine v y := by
  constructor
  · rw [tagTime,source,raw,←List.append_assoc]
    exact (h.admitted.path v).same
  have g := phase b false
  rw [Bool.xor_false] at g
  obtain ⟨y,d,r⟩ := h.resume g
  rw [time,run_add,(handoff _ _).eq]
  exact ⟨y,d,(r _).eq⟩

end Rule30.ForwardLoom.Rejoin
