import Rule30.HiddenTileSpruceScope

/-! Each comparison eventually has the alternating half-line
as far as the observed tap. It excludes all three matches. -/
namespace Rule30.HiddenTile.Spruce.Scope
variable {X : Nat → Row} {x : Row} {t d j : Nat} {r : Int}

theorem edge (h : Clean x (-1834)) (l : 3501≤t) :
    Clean (run x t) (-1056) := by
  have a : Clean (run x 3501) (-1056) := h.reach 389
  have z := a.stays (by decide) (t-3501)
  rwa [←run_add,Nat.add_sub_of_le l] at z

theorem settled (u : Clean (X t) (-1056)) (v : Clean (X (t+1)) (-1056)) :
    ¬across (X (t+1)) ∧ ¬vertical X (t+1) ∧ ¬suffix X (t+1) := by
  have a : X t (-1056)=true := u _ (by decide)
  have b : X (t+1) (-1056)=true := v _ (by decide)
  refine ⟨?_,?_⟩
  · intro h
    have e := h 2 (by decide)
    have f : X (t+1) (-1068+↑(2:Nat))=true := v _ (by decide)
    rw [f] at e
    revert e;decide
  unfold vertical suffix
  rw [history,history,a,b]
  unfold pushBit
  simp only [Bool.toNat_true]
  omega

theorem blocked {a : Nat} (p : a≤6255) (g : Clean (X a) (-1834))
    (f : ∀ i,X (a+i)=run (X a) i) (l : 9800≤t) (v : Bool) (q : Prop) :
    agrees X v q t := by
  have c (k : Nat) (m : 9799≤k) : Clean (X k) (-1056) := by
    have y := edge g (by omega : 3501≤k-a)
    rwa [←f,Nat.add_sub_of_le (by omega)] at y
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  obtain ⟨h,i,j⟩ := settled (c u (by omega)) (c (u+1) (by omega))
  exact ⟨iff_of_false h (by omega),iff_of_false i (by omega),iff_of_false j (by omega)⟩

theorem substitute {Y : Nat → Row} (e : ∀ i,i<t → X i=Y i) :
    history X t=history Y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history,history,ih (fun i l => e i (by omega)),e t (by omega)]

theorem normal (b : Bool) (t : Nat) : agrees (run (load b)) b False t := by
  by_cases l : t<9800
  · have a := checked (j:=0) (r:= -2200) (d:=9800) (by decide) (ordinary b) l
    have e : ∀ i, i<t+1 → edit (load b) 9800 (-2200) i=run (load b) i :=
      fun i g => if_pos (by omega)
    simp only [agrees,vertical,suffix,e t (by omega),substitute e] at a
    simpa [agrees,vertical,suffix] using a

  exact blocked (X:=run (load b)) (a:=6157) (by decide) (launched b)
    (fun _ => run_add ..) (by omega) _ _

theorem edited {a : Nat} (h : Clean (edit (load true) d r a) (-1834))
    (l : d≤a) (u : a≤6255) (s : r= -12000+↑d+↑j)
    (q : scan false d j 9800 0 (Plate.full true) 0=true) (t : Nat) :
    agrees (edit (load true) d r) false (d=6255) t := by
  by_cases v : t<9800
  · exact checked s q v
  exact blocked u h (continues _ _ _ _ l) (by omega) _ _

end Rule30.HiddenTile.Spruce.Scope
