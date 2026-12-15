import Rule30.ForwardLoomHistoryBand

/-! A finite chronological right strip separates all times. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Duel (Layout)
open Sync (ticks)
open Prefix (End)

variable {m n i j u v : Nat} {b c : Bool} {r : Int} {x y : Row}

structure Strip (r : Int) (x y : Row) : Prop where
  left : End x r
  right : End y r
  cells : ∀ l,0≤l → l≤r → x l=y l

theorem Strip.symm (h : Strip r x y) : Strip r y x :=
  ⟨h.right,h.left,fun _ a b => (h.cells _ a b).symm⟩

theorem Strip.high (h : Strip r x y) (i : Int) (a : 0≤i) : x i=y i := by
  by_cases e : i≤r
  · exact h.cells _ a e
  rw [h.left.2 _ (by omega),h.right.2 _ (by omega)]

theorem space (m n : Nat) : ↑(plan m n).ticks≤(plan m n).tap := by
  rw [Layout.tap,ForwardLoom.Duel.location]
  have h : 32*(plan m n).ticks≤143*(plan m n).east := enough m n
  omega

theorem Strip.digits (h : Strip r (snapshot m n b u) (snapshot i j c v)) (k : Nat)
    (a : k≤Duel.address (Duel.size m n)) (d : k≤Duel.address (Duel.size i j)) :
    key (Duel.size m n) m%2^k=key (Duel.size i j) i%2^k := by
  rw [snapshot,snapshot,installed,installed] at h
  exact Layout.bandDigits _ _ h.left h.right h.cells (space m n) a d
    (offset m n) (offset i j) (calibration m n b a) (calibration i j c d)

theorem Strip.length (h : Strip r (snapshot m n b u) (snapshot i j c v)) :
    Duel.size m n=Duel.size i j := by
  rcases Nat.lt_trichotomy (Duel.size m n) (Duel.size i j) with a|a|a
  · exact False.elim (ForwardLoom.History.longer a (Strip.digits h (Duel.size m n+2)
      (by dsimp [Duel.address];omega) (by dsimp [Duel.address];omega)))
  · exact a
  exact False.elim (ForwardLoom.History.longer a (Strip.digits h.symm (Duel.size i j+2)
    (by dsimp [Duel.address];omega) (by dsimp [Duel.address];omega)))

theorem Strip.operands (h : Strip r (snapshot m n b u) (snapshot i j c v)) : m=i ∧ n=j := by
  have l := Strip.length h
  have e := Strip.digits h (Duel.address (Duel.size m n)) (Nat.le_refl _) (by rw [l];omega)
  rw [←l] at e
  have f : m=i := ForwardLoom.History.count (N:=Duel.size m n)
    (by dsimp [Duel.size];omega) (by dsimp [Duel.size];omega)
    (by rw [l];dsimp [Duel.size];omega) e
  exact ⟨f,by dsimp [Duel.size] at l;omega⟩

theorem Strip.unique (h : Strip r (snapshot m n b u) (snapshot i j c v)) :
    m=i ∧ n=j ∧ b=c ∧ u=v := by
  obtain ⟨rfl,rfl⟩ := h.operands
  have t : u=v := by
    rw [snapshot,snapshot,installed,installed] at h
    have a := Layout.pinned _ h.left
    have d := Layout.pinned _ h.right
    omega
  subst v
  apply History.unique
  suffices a : start m n b=start m n c by rw [snapshot,snapshot,a]
  apply Classical.byContradiction
  intro e
  obtain ⟨w,g⟩ := exists_rightmost (r:=(plan m n).left+↑(plan m n).width) e
    (fun i l => by rw [installed,installed,Layout.blank _ _ _ (by omega),Layout.blank _ _ _ (by omega)])
  have l : 0≤w := by
    by_cases a : b=c
    · exact False.elim (e (by rw [a]))
    have z := level m n b
    have p := level m n c
    by_cases l : 0≤w
    · exact l
    have f := (g.after (ticks (Duel.size m n))).2 (plan m n).tap (by
      have q : ↑(ticks (Duel.size m n))≤(plan m n).tap := space m n
      omega)
    rw [snapshot,f] at z
    exact False.elim (a (Bool.eq_iff_iff.mpr (z.symm.trans p)))
  exact (g.after u).1 (h.high _ (by omega))

end Rule30.SparseTag.History
