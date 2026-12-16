import Rule30.TrackQuorumPursuit

/-! Once a dark path has a high to its east, some such high stays
at or west of that same column on every subsequent row. An eventual
zero path with unit eastward speed must therefore escape to the west. -/
namespace Rule30.TrackQuorum.Pursuit
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

variable {x : Row} {s : Nat → Int} {a j : Int} {cut u : Nat}

theorem advance (l : Slow s cut) (d : Dark x s cut) (t : cut≤u)
    (g : East x s u j) : ∃i,i≤j ∧ East x s (u+1) i := by
  have r := l u t
  have h (i : Int) (b : s u+1≤i) (v : run x (u+1) i=true) : East x s (u+1) i := by
    by_cases y : s (u+1)=i
    · rw [←y,d _ (by omega)] at v;contradiction
    exact ⟨by omega,v⟩
  have far (n : Nat) (k : Int) (b : k≤s u+n) (v : East x s u k) :
      ∃i,i≤k ∧ East x s (u+1) i := by
    induction n generalizing k with
    | zero => have := v.1;omega
    | succ n ih =>
      have q := v.1
      by_cases e : s u+1=k
      · refine ⟨k,by omega,h _ (by omega) ?_⟩
        rw [run,step,localRule,show k-1=s u by omega,d _ t,v.2]
        rfl
      have prev (i : Int) (y : s u≤i) (z : i<k) (w : run x u i=true) :
          ∃m,m≤k ∧ East x s (u+1) m := by
        by_cases f : s u=i
        · rw [←f,d _ t] at w;contradiction
        obtain ⟨m,g,j⟩ := ih i (by omega) ⟨by omega,w⟩
        exact ⟨m,by omega,j⟩
      cases z : run x u (k-1)
      · cases y : run x u (k-1-1)
        · refine ⟨k-1,by omega,h _ (by omega) ?_⟩
          rw [run,step,localRule,y,z,Int.sub_add_cancel,v.2]
          rfl
        exact prev _ (by omega) (by omega) y
      exact prev _ (by omega) (by omega) z
  exact far (j-s u).toNat j (by omega) g

theorem blocked (l : Slow s cut) (d : Dark x s cut) (t : cut≤u)
    (g : East x s u j) : ∀v,u≤v → s v<j := by
  have every (n : Nat) : ∃i,i≤j ∧ East x s (u+n) i := by
    induction n with
    | zero => exact ⟨j,Int.le_refl _,g⟩
    | succ n ih =>
      obtain ⟨i,b,v⟩ := ih
      obtain ⟨k,h,w⟩ := advance l d (by omega) v
      exact ⟨k,by omega,w⟩
  intro v b
  obtain ⟨i,h,w,_⟩ := every (v-u)
  rw [Nat.add_sub_of_le b] at w
  omega

theorem westward (e : Center.Edge x a) (l : Slow s cut) (d : Dark x s cut)
    (t : cut≤u) (g : East x s u j) (A : Int) :
    ∃v,cut≤v ∧ ∀r,v≤r → s r<A := by
  obtain ⟨v,b,i,h,z⟩ := escape e l d t g (j-A).toNat
  exact ⟨v,b,fun r p => Int.lt_of_lt_of_le (blocked l d b z _ p) (by omega)⟩

theorem edge (p : CTS.Program) (w : Word) (u : Nat) :
    run ((Queue.code p).row w) u (Queue.stop p+u)=true := by
  have h : ∀i>Queue.stop p,((Queue.code p).row w) i=false := by
    intro i t
    rw [Queue.encoded,Queue.outside p w i (.inr t)]
  change Ruler.frame ((Queue.code p).row w) u (Queue.stop p)=true
  rw [(Pulse.dark h _).1,Queue.encoded,Queue.prepared]
  have v : ∀i>Queue.stop p,(Queue.panel p).e.seed i=false := HeadSplit.above _ _
  rw [(Pulse.dark v _).1]
  change HeadSplit.header (Queue.data p).length _ ((Queue.data p).length+1)=true
  rw [HeadSplit.header,if_pos (.inr rfl)]

theorem dichotomy (p : CTS.Program) (w : Word) (l : Slow s cut)
    (d : Dark ((Queue.code p).row w) s cut) :
    (∀u,cut≤u → Queue.stop p+u<s u) ∨ (∀A : Int,∃v,cut≤v ∧ ∀r,v≤r → s r<A) := by
  by_cases a : ∃u,cut≤u ∧ s u≤Queue.stop p+u
  · obtain ⟨u,b,h⟩ := a
    have y := edge p w u
    by_cases k : s u=Queue.stop p+u
    · rw [←k,d _ b] at y;contradiction
    exact .inr (westward (TrackQuorum.edge p w) l d b ⟨by omega,y⟩)
  exact .inl (fun u b => Int.lt_of_not_ge (fun h => a ⟨u,b,h⟩))

end Rule30.TrackQuorum.Pursuit
