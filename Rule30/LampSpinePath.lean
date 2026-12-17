import Rule30.LampSpineLink
import Rule30.LampSpineGroups

/-!
A single infinite path, computed online from one site number and
nineteen cells of each current row. It returns to site one exactly
one pass after each occurrence of the stationary literal.
-/
namespace Rule30.Quick.LampSpine
open LampRelay (literal)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

variable {x i : Nat} {u : Row}

theorem valid.connected (p : valid x i) : connects x i=true := by
  let v := x%2048
  have h : v<2048 := Nat.mod_lt _ (by decide)
  have e := groups i (v/256) p.1 (by omega) ⟨v%256,by omega⟩
  dsimp only at e
  rw [show v/256*256+v%256=v by omega] at e
  have a : Agree x v 11 := Agree.truncate x 11
  have k := p.2
  rw [enabled,equal a] at k
  exact sound x i (k:=11) (d:=8) (by decide) (e k)

def field (u : Row) := Watched.pack (List.ofFn fun j : Fin 19 => u (site j.val))

def read (u : Row) (a : Int) := site (pick (field u) (a-1).toNat)

def follow (u : Row) : Nat → Int
  | 0 => 1
  | n+1 => read (run u (8*n)) (follow u n)

theorem locality {v : Row} (h : ∀ j : Int, 1≤j → j≤19 → u j=v j) (a : Int) :
    read u a=read v a := by
  have p : (fun j : Fin 19 => u (site j.val))=(fun j : Fin 19 => v (site j.val)) := by
    funext j
    apply h <;> unfold site <;> omega
  rw [read,read,field,field,p]

theorem field_agrees (x : Nat) : Agree (field (row x)) x 19 := by
  intro i h
  rw [field,Watched.pack_bit,List.getElem?_eq_getElem (by simp [h]),List.getElem_ofFn]
  exact right 0 x i

theorem route (x i : Nat) : read (row x) (site i)=site (pick x i) := by
  have a := field_agrees x
  have e := same (i:=i) (fun t l => Agree.sweep (a.smaller (by omega))) (xor a i).sweep
  rw [read,show (site i-1).toNat=i by unfold site;omega,pick,e]
  rfl

theorem location (p : valid x 0) (n : Nat) :
    ∃ i, valid (word x n) i ∧ follow (row x) n=site i := by
  induction n with
  | zero => exact ⟨0,p,rfl⟩
  | succ n ih =>
    obtain ⟨i,a,d⟩ := ih
    refine ⟨_,(selected a.connected).1,?_⟩
    rw [follow,d,p.correct.1.round,route]

theorem walks (p : valid x 0) (n : Nat) :
    Link (run (row x) (8*n)) (follow (row x) n) (follow (row x) (n+1)) := by
  obtain ⟨i,a,d⟩ := location p n
  have k := selected a.connected
  rw [follow,d,p.correct.1.round,route]
  exact link a k.1 k.2.1 k.2.2

structure Infinite (u : Row) : Prop where
  path : ∀ n, Link (run u (8*n)) (follow u n) (follow u (n+1))
  every : ∀ t, literal.fires (run u t) ↔ ∃ n, t=8*n ∧ follow u (n+1)=1
  returns : ∀ n, ∃ j, n≤j ∧ j≤n+150 ∧ literal.fires (run u (8*j))

theorem infinite (p : valid x 0) : Infinite (row x) := by
  have h := p.correct.1
  refine ⟨walks p,?_,?_⟩
  · intro t
    constructor
    · intro e
      obtain ⟨n,rfl,_⟩ := (LampRelay.timed h _).mp e
      exact ⟨n,rfl,(walks p n).target.mpr e⟩
    rintro ⟨n,rfl,d⟩
    exact (walks p n).target.mp d
  intro n
  obtain ⟨j,l,r,m⟩ := LampNand.recurring false h n
  exact ⟨j,l,r,(LampRelay.timed h _).mpr ⟨j,rfl,m⟩⟩

theorem restart (h : Ready x) (t : Nat) (e : literal.fires (run (row x) t)) :
    Infinite (run (row x) (t+8)) := by
  obtain ⟨i,rfl,d⟩ := (LampRelay.timed h _).mp e
  rw [run_add,h.round,(h.stable _).pass]
  exact infinite (initial (h.stable i) ((LampNand.zero_iff _).mp d))

theorem window (h : Ready x) (r : Nat) :
    ∃ t, r≤t ∧ t<r+1208 ∧ literal.fires (run (row x) t) ∧
      Infinite (run (row x) (t+8)) := by
  obtain ⟨j,l,d,m⟩ := LampNand.recurring false h ((r+7)/8)
  change j≤(r+7)/8+150 at d
  have e := (LampRelay.timed h (8*j)).mpr ⟨_,rfl,m⟩
  exact ⟨_,by omega,by omega,e,restart h _ e⟩

end Rule30.Quick.LampSpine
