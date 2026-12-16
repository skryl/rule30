import Rule30.TrackQuorumPhase

/-! Choose at most k+1 dates on one ray so that precisely one
phase reads zero at all the dates. The schedule depends only on
the board and k. It is computed by finite search. -/
namespace Rule30.TrackQuorum.Phase
open Rotor.Front.Pair.Compass.Queue (Panel)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def keep (q : Panel) (k d : Nat) (xs : List Nat) := xs.filter fun x => !bit q k (x+d)
def quiet (q : Panel) (k s : Nat) (dates : List Nat) := ∀d∈dates,bit q k (s+d)=false

def cut (q : Panel) (k r s : Nat) :=
  ((List.range (2^k)).find? fun i => bit q k (r+i)!=bit q k (s+i)).getD 0

def pick (q : Panel) (k r s : Nat) (xs : List Nat) :=
  let d := cut q k r s
  if 2*(keep q k d xs).length≤xs.length then d else d+2^k

def sieve (q : Panel) (k : Nat) : Nat → List Nat → Nat × List Nat
  | 0,xs => (xs.headD 0,[])
  | _+1,[] => (0,[])
  | _+1,[r] => (r,[])
  | n+1,r::s::tail =>
    let d := pick q k r s (r::s::tail)
    let next := sieve q k n (keep q k d (r::s::tail))
    (next.1,d::next.2)

variable {q : Panel} {k r s d : Nat} {xs : List Nat}

theorem partition (q : Panel) (k d : Nat) (xs : List Nat) :
    (keep q k d xs).length+(keep q k (d+2^k) xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keep at *
    simp only [List.filter_cons,←Nat.add_assoc x d,flip,Bool.not_not,List.length_cons]
    cases h : bit q k (x+d) <;> simp only [Bool.not_false,Bool.not_true,if_true,
      Bool.false_eq_true,if_false,List.length_cons] <;> omega

theorem separate (q : Panel) (k r s : Nat) (a : r<cycle k) (b : s<cycle k) (l : r≠s) :
    cut q k r s<2^k ∧ bit q k (r+cut q k r s)≠bit q k (s+cut q k r s) := by
  unfold cut
  cases e : (List.range (2^k)).find? (fun i => bit q k (r+i)!=bit q k (s+i)) with
  | none =>
    apply False.elim
    apply l
    have g := (distinguish q k r s).mp (fun i h => by
      have u := List.find?_eq_none.mp e i (List.mem_range.mpr h)
      simpa using u)
    rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at g
  | some i =>
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some e),by have u := List.find?_some e;exact bne_iff_ne.mp u⟩

theorem kept : r∈keep q k d xs ↔ r∈xs ∧ bit q k (r+d)=false := by
  simp [keep]

theorem pickSplit (q : Panel) (k r s : Nat) (xs : List Nat)
    (a : r<cycle k) (b : s<cycle k) (l : r≠s) (u : r∈xs) (v : s∈xs) :
    let d := pick q k r s xs
    d<cycle k ∧ 0<(keep q k d xs).length ∧ 2*(keep q k d xs).length≤xs.length := by
  obtain ⟨g,h⟩ := separate q k r s a b l
  have p (i : Nat) (e : bit q k (r+i)≠bit q k (s+i)) : 0<(keep q k i xs).length := by
    apply List.length_pos_iff.mpr
    by_cases y : bit q k (r+i)=false
    · exact List.ne_nil_of_mem (kept.mpr ⟨u,y⟩)
    exact List.ne_nil_of_mem (kept.mpr ⟨v,by
      cases z : bit q k (r+i) <;> cases w : bit q k (s+i) <;>
        rw [z,w] at e <;> first | rfl | contradiction⟩)
  dsimp only
  dsimp only [pick]
  split
  · exact ⟨by unfold cycle;rw [Nat.pow_succ];omega,p _ h,by assumption⟩
  refine ⟨by unfold cycle;rw [Nat.pow_succ];omega,p _ ?_,?_⟩
  · rw [←Nat.add_assoc,←Nat.add_assoc s,flip,flip]
    simp [h]
  have := partition q k (cut q k r s) xs
  omega

def Good (q : Panel) (k n : Nat) (xs : List Nat) (z : Nat × List Nat) :=
  z.1∈xs ∧ z.2.length≤n ∧ (∀i∈z.2,i<cycle k) ∧ ∀x∈xs,quiet q k x z.2 ↔ x=z.1

theorem singleton (q : Panel) (k n r : Nat) : Good q k n [r] (r,[]) := by
  simp [Good,quiet]

theorem sieved (q : Panel) (k n : Nat) (xs : List Nat)
    (p : 0<xs.length) (l : xs.length≤2^n) (f : ∀x∈xs,x<cycle k) (u : xs.Nodup) :
    Good q k n xs (sieve q k n xs) := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] => contradiction
    | [r] => exact singleton q k 0 r
    | _::_::_ => simp at l
  | succ n ih =>
    match xs with
    | [] => contradiction
    | [r] => exact singleton q k (n+1) r
    | r::s::tail =>
      let xs := r::s::tail
      let d := pick q k r s xs
      let ys := keep q k d xs
      have a : r∈xs := by simp [xs]
      have b : s∈xs := by simp [xs]
      have z : r≠s := fun v => (List.nodup_cons.mp u).1 (by simp [v])
      obtain ⟨g,h,t⟩ := pickSplit q k r s xs (f _ a) (f _ b) z a b
      have size : 2*ys.length≤(r::s::tail).length := t
      have sub : ys.Sublist xs := List.filter_sublist
      have e := ih ys h (by rw [Nat.pow_succ] at l;omega)
        (fun i y => f _ (sub.subset y)) (u.sublist sub)
      let m := sieve q k n ys
      change Good q k (n+1) xs (m.1,d::m.2)
      obtain ⟨a,b,t,w⟩ := e
      have q₁ : m.1∈ys := a
      refine ⟨sub.subset a,Nat.succ_le_succ b,?_,?_⟩
      · intro i e
        rcases List.mem_cons.mp e with rfl|e
        · exact g
        exact t _ e
      intro i c
      simp only [quiet,List.forall_mem_cons]
      constructor
      · exact fun y => (w _ (kept.mpr ⟨c,y.1⟩)).mp y.2
      intro y
      subst i
      exact ⟨(kept.mp q₁).2,(w _ a).mpr rfl⟩

end Rule30.TrackQuorum.Phase
