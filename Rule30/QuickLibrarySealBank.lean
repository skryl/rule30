import Rule30.QuickLibrarySealRoute

/-!
One nonempty finite patch supplies stations arbitrarily far out,
without requiring a new input for each one. A separate encoding lets
one prescribe both records and the address at the first load. The
two settings differ at exactly one higher initial site.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

/-- The launch flip and the two records are independent literal bits. -/
def pulse : Row := edit plate 0

theorem pulse_patch : Patch pulse 0 0 := by
  exact ⟨fun i hi => if_neg (by omega),fun i hi => if_neg (by omega),
    fun h => (edit_exact plate 0 0).mpr rfl (congrFun h 0)⟩

theorem difference (r : Int) (neg : r<0) (t : Nat) (s : Keys) (d : Bits) (tail : Row) (i : Int) :
    encode pulse r t s d tail true i≠encode pulse r t s d tail false i ↔ i=0 := by
  by_cases p : r<i
  · rw [higher pulse r t s d tail true i p,higher pulse r t s d tail false i p]
    exact edit_exact plate 0 i
  have z : i≠0 := by omega
  simp [encode,put,p,z]

theorem fixed {r : Int} (neg : r<0) (t : Nat) (s : Keys) (d : Bits) (tail : Row)
    (on : Bool) (k : Int) (low : ∀ i<k, tail i=plate i) (i : Int) :
    (i<min (r-2) k → encode pulse r t s d tail on i=plate i) ∧
    (0<i → encode pulse r t s d tail on i=plate i) := by
  constructor
  · intro h
    rw [lower _ _ _ _ _ _ _ _ (by omega),low _ (by omega)]
  intro h
  rw [higher _ _ _ _ _ _ _ _ (by omega)]
  cases on <;> simp [pulse,edit,show i≠0 by omega]

/-- Every nonempty finite patch, however many perturbations it contains,
has these operating stations on a single unaltered trajectory. -/
theorem bank {x : Row} {l h : Int} (p : Patch x l h) (n : Nat)
    (large : 3≤n) (far : h-↑n+810<l) :
    ∃ r : Int, l-2*↑(periodAt n)≤r ∧ r≤h-↑n ∧
      ∃ t s, Station x r n t s ∧ Acts x r n t s true ∧
        ∀ m, let a := address x r n t s m
             let b := result x r n t s m
             address x r n t s (m+1)=(!a) ∧
             choose a (load x r n t s (m+1))=b ∧
             choose a (written x r n t s (m+1))=b ∧
             (mixed x r n t s (m+1)).2.2=(b ^^ result x r n t s (m+1)) := by
  obtain ⟨r,hi,lo,t,s,g⟩ := p.install far large
  refine ⟨r,lo,hi,t,s,g,g.run,fun m => ?_⟩
  obtain ⟨a,b,c⟩ := g.run.reuse m
  exact ⟨a,b,c,(g.run.consecutive m).1⟩

/-- The depth and the three logical input bits may be specified
independently. The rest of the lower half line is free. -/
theorem program (n : Nat) (large : 811≤n) :
    ∃ r : Int, -2*↑(periodAt n)≤r ∧ r≤ -↑n ∧
      ∃ t s, Station pulse r n t s ∧
        ∀ (d : Bits) (tail : Row) (on : Bool),
          let y := encode pulse r t s d tail on
          Acts y r n t s on ∧ load y r n t s 0=d ∧ written y r n t s 0=flip d ∧
          choose d.1 (load y r n t s 1)=(choose d.1 d ^^ on) := by
  obtain ⟨r,hi,lo,t,s,g⟩ := pulse_patch.install (n:=n) (by omega) (by omega)
  refine ⟨r,by omega,by omega,t,s,g,fun d tail a => ?_⟩
  obtain ⟨e,f,_,_,k⟩ := g.commit pulse_patch (by omega) d tail a
  exact ⟨g.runs d tail a,e,f,k⟩

end Rule30.Quick.Seven.Library.Seal
