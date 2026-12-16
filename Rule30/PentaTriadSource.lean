import Rule30.PentaTriadTrace

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

theorem sound {n : Nat} (e : output p s n=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases h : Two.stopped p s
    · exact ⟨0,h⟩
    obtain ⟨m,l,_,early,later⟩ := exitTime h
    by_cases a : n<m
    · rw [early _ a] at e;contradiction
    have f := later (n-m)
    rw [Nat.sub_add_cancel (by omega),e] at f
    obtain ⟨k,g⟩ := ih (n-m) (by omega) f.symm
    exact ⟨k+1,g⟩

theorem complete (e : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,∀n,k≤n → output p s n=true := by
  obtain ⟨n,h⟩ := e
  induction n generalizing s with
  | zero => exact ⟨0,fun i _ => success h i⟩
  | succ n ih =>
    by_cases a : Two.stopped p s
    · exact ⟨0,fun i _ => success a i⟩
    obtain ⟨m,_,_,_,later⟩ := exitTime a
    obtain ⟨k,g⟩ := ih (s:=Two.step p s) h
    refine ⟨k+m,fun i l => ?_⟩
    have f := later (i-m)
    rw [Nat.sub_add_cancel (by omega),g _ (by omega)] at f
    exact f

theorem correct (p : Program Q) (s : Two.Config Q) :
    (∃n,output p s n=true) ↔ Halts (Two.step p) (Two.stopped p) s := by
  refine ⟨fun ⟨_,e⟩ => sound e,?_⟩
  intro h
  obtain ⟨k,g⟩ := complete h
  exact ⟨k,g k (Nat.le_refl _)⟩


open DoubleRelay.Bobbin

def instanceFor (p : Two.CM.Table) (σ : Two.CM.State) :=
  Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p σ))

theorem universal (p : Two.CM.Table) (σ : Two.CM.State) :
    (∃n,output Universal.program (instanceFor p σ) n=true) ↔ Two.CM.Terminates p σ := by
  rw [correct,instanceFor,Fixed.start,Universal.fixed,Two.CM.correct,Two.CM.partialRun]


end Rule30.Penta.Triad
