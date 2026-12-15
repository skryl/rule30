import Rule30.QuickStopFreeSpanShift

/-! A single remote initial cell that matters to the occurrence of any report. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

def Ring (x : Row) := ∃t,reports x t

def At (n : Nat) := ∃(x y : Row) (i : Int),
    Primed x ∧ Primed y ∧ 21+↑n≤i ∧ (∀j,j≠i → x j=y j) ∧
    x i≠y i ∧ Queue.Stable x ∧ Ring y

theorem Fast.ring (h : Fast x k) : Ring x :=
  ⟨_,(h.loss.2.1 _).mpr rfl⟩

theorem quiet_iff (a : Primed x) :
    ¬Ring x ↔ ∀k,issued x k=false := by
  constructor
  · intro h k
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨j,f⟩ := earliest (p:=issued x) ⟨_,g⟩
    exact h ⟨_,(a.exact.2.2.2 _).mpr ⟨_,f,rfl⟩⟩
  rintro h ⟨t,r⟩
  obtain ⟨j,f,_⟩ := (a.exact.2.2.2 _).mp r
  exact Bool.false_ne_true ((h j).symm.trans f.1)


theorem silent (a : Primed x) : ¬Ring x ↔ Queue.Stable x := by
  constructor
  · intro g t
    exact a.running (k:=t+1) (fun j _ => (quiet_iff a).mp g j) (by omega)
  rintro s ⟨t,r⟩
  obtain ⟨_,f,l⟩ := (a.exact.2.2.2 _).mp r
  exact (Map.loss a f l.symm).unstable s

def splice (x y : Row) (n : Nat) : Row :=
  fun i => if i<21+↑n then y i else x i

theorem agree (x y : Row) (n : Nat) : Prefix y (splice x y n) n :=
  fun _ h => (if_pos h).symm

theorem single (a : Primed x) (b : Primed y) (p : Prefix x y n) (s : Queue.Stable x)
    (g : Ring (splice x y m)) : At n := by
  have order {l} (h : Ring (splice x y l)) : n<l := by
    apply Nat.lt_of_not_ge
    intro le
    have e : splice x y l=x := by
      funext i
      unfold splice
      split
      · exact (p i (by omega)).symm
      rfl
    rw [e] at h
    exact (silent a).mpr s h
  induction m with
  | zero => have := order g;omega
  | succ m ih =>
    by_cases q : Ring (splice x y m)
    · exact ih q
    have l := order g
    have v := (agree x y m).prime b

    have d (j : Int) (u : j≠21+↑m) : splice x y m j=splice x y (m+1) j := by
      unfold splice
      split <;> split <;> first | rfl | omega
    refine ⟨_,_,21+↑m,v,(agree x y (m+1)).prime b,by omega,d,?_,(silent v).mp q,g⟩
    intro u
    have e : splice x y m=splice x y (m+1) := by
      funext j
      by_cases w : j=21+↑m
      · rwa [w]
      exact d _ w
    exact q (e.symm ▸ g)

theorem Boundary.bit (b : Boundary x) (n : Nat) : At n := by
  obtain ⟨w,k,p,h⟩ := b.2.2 n
  have q := agree x (code.row w) (radius k)
  exact single b.1 h.1 p b.stable (h.retain (q.prime h.1) q (Nat.le_refl _)).ring

end Rule30.Quick.Stop.Free.Port.Span
