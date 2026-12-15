import Rule30.HiddenTileDrumRetreat

/-! Silence forces a cold interval extending faster than one
site per tick. This is a bound on agreement with a reference
solution, with no claim of propagation faster than light. -/
namespace Rule30.HiddenTile.Drum.Retreat
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → segment

def Edge (x : Row) (t j : Nat) :=
  Before (run x t) (field t) j ∧ run x t j≠field t j

def Silent (x : Row) := Before x (field 0) 25 ∧ ¬alarm.eventually x

def Hush (x : Row) (N : Nat) :=
  Before x (field 0) 25 ∧ ∀ t≤7*N+134, ¬alarm.fires (run x t)

variable {x : Row} {j k t N : Nat}

theorem Hush.west (a : Hush x N) (t : Nat) (n : t≤N) : Before (run x t) (field t) 16 := by
  have h : Before x (field 0) (↑(16:Nat)+9) := a.1
  have b : Before x (field 0) (↑(16:Nat)) := fun i l => a.1 i (by omega)
  have q : Until x (fixed 16) t := by
    refine ⟨b,?_⟩
    intro s ls
    apply Classical.byContradiction
    intro z
    obtain ⟨r,d,m⟩ := firstFailed b (failed.mp z)
    have l : r≤s := by
      by_cases c : s<r
      · exact False.elim (z (d.2 s c))
      omega
    have w : 9≤r := by
      by_cases c : r<9
      · exact False.elim (m.2 (h.margin r _ (by omega)))
      omega
    obtain ⟨u,f,_,_,y⟩ := m.heard d (by decide) w
    exact a.2 u (by omega) f.1
  exact q.cut

theorem Edge.lower (h : Edge x t j) (a : Hush x N) (n : t≤N) : 16≤j := by
  by_cases c : j<16
  · exact False.elim (h.2 (a.west t n _ (by omega)))
  omega

theorem earliest (a : Hush x N) (n : t≤N) (h : run x t j≠field t j) :
    ∃ k≤j, Edge x t k := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases u : ∀ i : Nat,i<j → run x t i=field t i
    · refine ⟨j,by omega,?_,h⟩
      intro i l
      by_cases q : i<16
      · exact a.west t n _ q
      have r := u i.toNat (by omega)
      rwa [show (↑i.toNat:Int)=i by omega] at r
    apply Classical.byContradiction
    intro no
    apply u
    intro i l
    apply Classical.byContradiction
    intro c
    obtain ⟨k,o,f⟩ := ih i l c
    exact no ⟨k,by omega,f⟩

theorem Edge.moves (h : Edge x t j) (a : Hush x N) (n : j+t≤N) :
    Moves ((t+7*j)%91) (segment (run x t) j 3) := by
  let p : Fin 91 := ⟨(t+7*j)%91,by omega⟩
  let z : Fin 8 := ⟨segment (run x t) j 3,short ..⟩
  have y : z.val.testBit 0≠field p.val 0 := by
    dsimp only [z]
    rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero,
      congruent (t:=p.val) (i:=0) (u:=t) (j:=j) (by unfold p;simp)]
    exact h.2
  have c := cover p z y
  dsimp only at c
  split at c
  · rename_i g
    have b : Absorb.Past x j 0 t := by
      refine ⟨by omega,?_⟩
      intro i u l
      rw [show i=t by omega]
      exact ⟨h.1,by omega⟩
    obtain ⟨i,f,_,_,o⟩ := Absorb.Node.apply (Absorb.all certificate _ g) c x j t
      (h.lower a (by omega)) b rfl rfl (fun u l => a.2 u (by omega))
    exact False.elim (a.2 i (by omega) f.1)
  exact c

theorem Edge.previous (h : Edge x (t+1) k) (a : Hush x N) (n : t+1≤N) :
    ∃ j≤k+1, Edge x t j := by
  have l := h.lower a n
  apply Classical.byContradiction
  intro no
  have b : ∀ i : Nat, i≤k+1 → run x t i=field t i := by
    intro i u
    apply Classical.byContradiction
    intro q
    obtain ⟨j,p,f⟩ := earliest a (by omega) q
    exact no ⟨j,by omega,f⟩
  apply h.2
  rw [run,←advance,step,step,show (↑k:Int)-1=↑(k-1) by omega,
    show (↑k:Int)+1=↑(k+1) by omega,b _ (by omega),b _ (by omega),b _ (by omega)]

theorem Edge.bound (h : Edge x t j) (a : Hush x N) (n : j+t≤N) (f : Edge x (t+1) k)
    (l : j≤k+1) : 7*j+cost ((t+7*j)%91)+12≤7*k+cost ((t+1+7*k)%91) := by
  let p := (t+7*j)%91
  let m := k+1-j
  have b := h.moves a n
  have u := b.1
  by_cases e : 23≤m
  · unfold m at e;omega
  have w := b.2 ⟨m,by omega⟩
  have q : 7*j+cost ((t+7*j)%91)+12≤7*k+cost ((t+1+7*k)%91) := by
    suffices g : cost p+19≤7*m+cost ((p+85+7*m)%91) by
      rw [show (p+85+7*m)%91=(t+1+7*k)%91 by unfold m p;omega] at g
      unfold p m at g;omega
    apply w
    intro i hi
    have v := Absorb.readNext h.1 (p:=p) rfl (w:=3) rfl
    change segment (run x (t+1)) (↑j-1) 3=Absorb.next p 3 (segment (run x t) j 3) at v
    change i.val≤m at hi
    change ((Absorb.next p 3 (segment (run x t) j 3)).testBit i.val=
      field (p+1) (↑i.val-1) ↔ i.val<m)
    rw [←v,word_bit _ _ i.isLt,congruent (t:=p+1) (i:=↑i.val-1)
      (u:=t+1) (j:=↑j-1+↑i.val) (by unfold p;omega)]
    unfold m at hi ⊢
    constructor
    · intro c
      by_cases d : i.val=k+1-j
      · rw [show (↑j:Int)-1+↑i.val=↑k by omega] at c
        exact False.elim (f.2 c)
      omega
    exact fun y => f.1 _ (by omega)
  exact q

theorem Edge.fast (h : Edge x t j) (a : Hush x N) (n : j+t≤N) {r : Nat} (u : Before x (field 0) r) :
    7*r+12*t≤7*j+cost ((t+7*j)%91) := by
  induction t generalizing j with
  | zero =>
    have l : r≤j := by
      by_cases c : j<r
      · exact False.elim (h.2 (u _ (by omega)))
      omega
    omega
  | succ t ih =>
    obtain ⟨i,l,f⟩ := h.previous a (by omega)
    have s := ih f (by omega)
    have b := f.bound a (by omega) h l
    omega

theorem Hush.fast (a : Hush x N) (n : j+t≤N) {r : Nat} (u : Before x (field 0) r)
    (l : 7*j+136<7*r+12*t) : run x t j=field t j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,p,h⟩ := earliest a (by omega) no
  have b := h.fast a (by omega) u
  have c := (h.moves a (by omega)).1
  omega

theorem Silent.hush (a : Silent x) (N : Nat) : Hush x N :=
  ⟨a.1,fun i _ g => a.2 ⟨i,g⟩⟩

theorem Silent.fast (a : Silent x) {r : Nat} (u : Before x (field 0) r)
    (l : 7*j+136<7*r+12*t) : run x t j=field t j :=
  (a.hush (j+t)).fast (Nat.le_refl _) u l

end Rule30.HiddenTile.Drum.Retreat
