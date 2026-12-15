import Rule30.DrainReach

/-! A uniform source-to-source compiler from marked cyclic tags to
ordinary empty-queue halting. The compiled table depends only on the
old program, its marked slot and an upper bound on appendant width. -/
namespace Rule30.Drain
open Plan (Target)
open CTS (next halted)

def tape (w : Word) := digit w ++ List.replicate (capacity w.length) (.clock true)

theorem setup (w : Word) : bits (tape w)=w ∧ Sized (tape w) := by
  obtain ⟨h,c,_,_⟩ := plain w
  obtain ⟨e,l,_,_⟩ := time_letters (capacity w.length)
  simp only [Sized,tape,bits_append,clocks,sum_join,h,e,List.append_nil,c,l,Nat.zero_add]
  exact ⟨trivial,enough _,power w.length,rfl⟩

variable (p : Target) (w : Word)

abbrev compile := (machine p).program
def zero : p.Phase := ⟨0,p.prog.positive⟩
def seed := (machine p).encode (.compute,zero p) (tape w)
abbrev initial := CTS.initial (compile p) (seed p w)
abbrev trace := iterateSource next (initial p w)

theorem start : state p (zero p) .compute (tape w)=initial p w := by
  have a : (machine p).site (.compute,zero p) false 0=0 := by
    simp [Machine.site,Machine.first,machine,controls,zero,Job.toNat]
  rw [state,Machine.input,a,Machine.place]
  exact congrArg (fun i => CTS.Config.mk (p:=compile p) i (seed p w))
    (Fin.ext (Nat.zero_mod _))

theorem correct :
    Halts next p.marked (CTS.initial p.prog w) ↔
      (machine p).Stops (.compute,zero p) (tape w) := by
  have e : source p (zero p) (tape w)=CTS.initial p.prog w := by
    rw [source,(setup w).1];rfl
  rw [←e]
  exact equivalence p _ _ (setup w).2

theorem exhaustion :
    Halts next p.marked (CTS.initial p.prog w) ↔ Halts next halted (initial p w) := by
  rw [correct,←start]
  exact Machine.exhaustion.symm

theorem pulse : Halts next p.marked (CTS.initial p.prog w) ↔
    Halts next (machine p).high (initial p w) := by
  rw [correct,←start]
  exact Machine.pulse.symm

theorem singleton : Halts next p.marked (CTS.initial p.prog w) ↔
    Halts next (fun c => c.tape=[true]) (initial p w) := by
  rw [correct,←start]
  exact Machine.singleton.symm

theorem terminal (h : Halts next p.marked (CTS.initial p.prog w)) :
    ∃ n>0, Machine.Safe (initial p w) (machine p).terminal n := by
  rw [←start]
  exact ((correct p w).mp h).final

end Rule30.Drain
