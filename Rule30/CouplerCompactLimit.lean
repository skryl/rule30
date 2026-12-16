import Rule30.CouplerCompact

/-! Extract a single infinite eastern continuation by repeatedly
choosing a bit compatible with unbounded survival. The resulting
continuation need not be eventually periodic. -/
namespace Rule30.Coupler.Wicket.Compact
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {a : Int} {k m n : Nat} {x y z : Row}

def Dense (a : Int) (n : Nat) (x : Row) :=
  ∀k,∃y,Survives y a k ∧ Same a n x y

def extend (x : Row) (a : Int) (n : Nat) (b : Bool) : Row :=
  fun i => if i=a+↑n then b else x i

theorem increase (d : Dense a n x) :
    ∃y,Dense a (n+1) y ∧ Same a n x y := by
  have sameBit (b : Bool) : Same a n x (extend x a n b) := by
    intro i l;rw [extend,if_neg (by omega)]
  have past (b : Bool) (y : Row) (s : Same a n x y) (h : y (a+↑n)=b) :
      Same a (n+1) (extend x a n b) y := by
    intro i l
    by_cases e : i=a+↑n
    · rw [extend,if_pos e,e,h]
    rw [extend,if_neg e,s _ (by omega)]
  by_cases q : Dense a (n+1) (extend x a n false)
  · exact ⟨_,q,sameBit false⟩
  refine ⟨_,?_,sameBit true⟩
  unfold Dense at q
  obtain ⟨u,e⟩ := Classical.not_forall.mp q
  intro k
  obtain ⟨y,h,s⟩ := d (max u k)
  refine ⟨y,⟨h.1,fun j l => h.2 j (by omega)⟩,past true y s ?_⟩
  cases v : y (a+↑n) with
  | true => rfl
  | false =>
    exact False.elim (e ⟨y,⟨h.1,fun j l => h.2 j (by omega)⟩,past false y s v⟩)

noncomputable def chain (h : Unbounded a) : (n : Nat) → {x : Row // Dense a n x}
  | 0 => ⟨fun i => bit (2+(i-a)),by
      intro k
      obtain ⟨y,v⟩ := h k
      exact ⟨y,v,fun i e => (v.1.1.1 i (by omega)).symm⟩⟩
  | n+1 => ⟨Classical.choose (increase (chain h n).property),
      (Classical.choose_spec (increase (chain h n).property)).1⟩

theorem nested (h : Unbounded a) (l : n≤m) :
    Same a n (chain h n).val (chain h m).val := by
  induction m with
  | zero => rw [show n=0 by omega];intro i _;rfl
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e];intro i _;rfl
    intro i g
    rw [ih (by omega) i g]
    have u := (Classical.choose_spec (increase (chain h m).property)).2
    rw [chain];exact u i (by omega)

noncomputable def diagonal (h : Unbounded a) : Row :=
  fun i => (chain h (i-a+1).toNat).val i

theorem whole (h : Unbounded a) (k : Nat) : Survives (diagonal h) a k := by
  obtain ⟨y,s,u⟩ := (chain h (width k)).property k
  apply limit s
  intro i l
  rw [←u i l,diagonal]
  exact (nested h (show (i-a+1).toNat≤width k by omega) i (by omega)).symm

theorem compact (a : Int) : Unbounded a ↔ Forever a := by
  constructor
  · intro h
    exact ⟨diagonal h,(whole h 0).1,fun j => (whole h (j+1)).2 j (by omega)⟩
  rintro ⟨x,r,l⟩ k
  exact ⟨x,r,fun j _ => l j⟩

end Rule30.Coupler.Wicket.Compact
