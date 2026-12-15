import Rule30.CompassBellApertureSevenWellGaps

/-!
One altered appendant matches one altered Rule 30 cell.
Both tails of this comparison evolve without further edits.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Spring (swap out atRound block tap unedited)
open FeedRail

variable {P : Profile} {σ : Engine P} {j : Nat → Nat} {r : Nat}

theorem instructions (σ : Engine P) :
    let t := scanner σ
    ∃ i : Bool → Nat, i false≠i true ∧
      ∀ b, i b<t.size ∧ t.program.rules (port σ b)=
        List.replicate (i b) false ++ true::List.replicate (t.size-i b-1) false := by
  let t := scanner σ
  let a (b : Bool) := Token.dc 28 (Scan.binary b true) (Scan.binary b true)
  refine ⟨fun b => t.addr (a b),?_,?_⟩
  · intro h
    change t.addr (a false)=t.addr (a true) at h
    have e := (t.decode 0 (a false)).2
    rw [Tag.Table.position,h,←Tag.Table.position,(t.decode 0 _).2] at e
    exact (show a true≠a false by decide) e
  intro b
  have w : t.width (a b)=t.size := by
    rw [Tag.Table.width,show t.delta (a b)=0 by rfl]
    rfl
  refine ⟨by rw [←show t.width (a b)=(scanner σ).size from w];exact t.spacing _,?_⟩
  rw [port,Tag.Table.rule]
  change t.encode [a b]=_
  simp only [Tag.Table.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Tag.Table.token,w]
  rfl

private theorem shiftSource (n : Nat) (x : Config σ) :
    iterateSource CTS.next x (n+1)=CTS.next (iterateSource CTS.next x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (CTS.next x)

theorem onetime (h : ∀ n m,n<m → j n<j m) (i : Nat) :
    signal j (atRound r) i=true ↔ i=j r := by
  have p (n : Nat) : n≤j n := by
    induction n with
    | zero => omega
    | succ n ih => have := h n (n+1) (by omega);omega
  rw [signal,List.any_eq_true]
  simp only [List.mem_range,Bool.and_eq_true,beq_iff_eq,atRound,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,g,rfl⟩;exact g.symm
  rintro rfl
  exact ⟨r,by have := p r;omega,rfl,rfl⟩

theorem before (h : ∀ n m,n<m → j n<j m) (a : Config σ) {i : Nat} (u : i≤j r) :
    play σ (signal j (atRound r)) a i=iterateSource CTS.next a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [play,choose,if_neg (by rw [onetime h];omega),ih (by omega),shiftSource]

theorem after (h : ∀ n m,n<m → j n<j m) (a c : Config σ)
    (u : play σ (signal j (atRound r)) a (j r+1)=c) (i : Nat) :
    play σ (signal j (atRound r)) a (j r+1+i)=iterateSource CTS.next c i := by
  induction i with
  | zero => exact u
  | succ i ih =>
    rw [←Nat.add_assoc,play,choose,if_neg (by rw [onetime h];omega),ih,shiftSource]

theorem untouched (b : Bool) {n : Nat} (h : n≤r) :
    block (Spring.initial swap b) (atRound r) n=run (Spring.initial swap b) (560*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,ih (by omega),Spring.replace,if_neg (by simp [atRound,show n≠r by omega]),
      ←run_add,←run_add,show 560*n+28+532=560*(n+1) by omega]

theorem changedRow (b : Bool) (r k : Nat) :
    let s := Spring.initial swap b
    let q := flip (run s (Spring.due r)) (tap r)
    block s (atRound r) (r+1+k)=run q (532+560*k) := by
  dsimp only
  induction k with
  | zero =>
    rw [Nat.add_zero,block,untouched b (Nat.le_refl r),Spring.replace,
      if_pos (by simp [atRound]),←run_add];rfl
  | succ k ih =>
    rw [←Nat.add_assoc,block,ih,Spring.replace,
      if_neg (by simp [atRound,show r+1+k≠r by omega]),
      ←run_add,←run_add,show 532+560*k+28+532=532+560*(k+1) by omega]

theorem opposite (b : Bool) (r : Nat) :
    let σ := setup swap
    let s := Spring.initial swap b
    let y := iterateSource CTS.next (initial σ b)
    let z := flip (run s (Spring.due r)) (tap r)
    ∃ i, (tape σ b).length≤i ∧ Fires σ (out s r) (y i) ∧
      ∃ t : Nat → Nat, (∀ n m,n<m → t n<t m) ∧
        let q := iterateSource CTS.next (choose σ (out s r) true (y i))
        (∀ k,
          let v := run z (560*(k+1)) (tap (r+1+k))
          v= !(out s (r+1+k)) ∧ Fires σ v (q (t k))) ∧
        (∀ j,(scanner σ).Mark (q j) ↔ ∃ k,t k=j ∧ out s (r+1+k)=false) := by
  let σ := setup swap
  let s := Spring.initial swap b
  let a := initial σ b
  let y := iterateSource CTS.next a
  let x := observed swap b (atRound r)
  let z := flip (run s (Spring.due r)) (tap r)
  obtain ⟨j,h,_,f,w⟩ := schedule σ b (atRound r)
  let u := play σ (signal j (atRound r)) a
  have p : u (j r)=y (j r) := before h a (Nat.le_refl _)
  have v : x r=out s r := by
    unfold x observed
    rw [untouched b (Nat.le_refl r),←run_add];rfl
  have e : Fires σ (out s r) (y (j r)) := by rw [←p,←v];exact f r
  let q := choose σ (out s r) true (y (j r))
  have g : u (j r+1)=q := by
    have l : u (j r+1)=choose σ (decide ((u (j r)).phase=port σ true))
        (signal j (atRound r) (j r)) (u (j r)) := rfl
    rw [l,p,e.choice,(onetime h _).mpr rfl]
  let t k := j (r+1+k)-(j r+1)
  have adjust (k : Nat) : j r+1+t k=j (r+1+k) :=
    Nat.add_sub_of_le (h _ _ (by omega))
  have late (k : Nat) : x (r+1+k)=run z (560*(k+1)) (tap (r+1+k)) := by
    unfold x observed
    rw [changedRow,←run_add,show 532+560*k+28=560*(k+1) by omega]
  refine ⟨j r,generated (f r),e,t,?_,?_,?_⟩
  · intro n m d
    have := h (r+1+n) (r+1+m) (by omega)
    rw [←adjust,←adjust] at this;omega
  · intro k
    refine ⟨Spring.effect b r k,?_⟩
    change Fires σ _ (iterateSource CTS.next q (t k))
    rw [←after h a q g,adjust,←late]
    exact f _
  intro i
  change (scanner σ).Mark (iterateSource CTS.next q i) ↔ _
  rw [←after h a q g,w]
  constructor
  · rintro ⟨n,d,c⟩
    have m : r<n := by
      rcases Nat.lt_trichotomy r n with l|l|l
      · exact l
      · subst n;omega
      have := h _ _ l;omega
    obtain ⟨k,rfl⟩ : ∃ k,n=r+1+k := ⟨n-(r+1),by omega⟩
    have t0 : x (r+1+k)=true := c
    rw [late,Spring.effect,Bool.not_eq_true'] at t0
    exact ⟨k,by have := adjust k;omega,t0⟩
  rintro ⟨k,rfl,c⟩
  refine ⟨r+1+k,(adjust k).symm,?_⟩
  change x (r+1+k)=true
  rw [late,Spring.effect,c];rfl

end Rule30.Watched.Control.Seven.Edge.Well
