import Rule30.CyclicScanBobbinCircuitLaunch

/-! The generated target is fed straight back to Bobbin. Every later binary queue and rule phase agree after the first target generation. The two executions have the same exhaustion verdict. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

open HiddenTile.Ivy.Fifo (tick table)
variable {ι : Type}

theorem timing (σ : ι → Bool) (gs : Program ι) :
    phase (nextDate σ gs)=phase gs.length := by
  have h := congrArg State.write (launchAt σ gs)
  rw [read,scan.write,show (0:Digit)=phase 0 from rfl,scan.write,Nat.zero_add,
    evaluate,List.length_map] at h
  rw [nextDate,stamp,←launch]
  exact h

theorem follows {x y : Word} {t d : Nat} (a : phase t=phase d)
    (e : line source x t=line source y d) (k : Nat) :
    line source x (t+k)=line source y (d+k) := by
  induction k with
  | zero => rw [Nat.add_zero,Nat.add_zero,e]
  | succ k ih =>
    have h : table source (t+k)=table source (d+k) := by
      change birth (phase (t+k))=birth (phase (d+k))
      apply congrArg birth
      have v : t%5=d%5 := congrArg Fin.val a
      apply Fin.ext
      change (t+k)%5=(d+k)%5
      omega
    rw [←Nat.add_assoc,←Nat.add_assoc,tick,tick _ y,h,ih]

theorem continued (σ : ι → Bool) (gs : Program ι) (k : Nat) :
    line source (seed σ gs) (nextDate σ gs+k)=line source (evaluate σ gs) (gs.length+k) :=
  follows (timing σ gs) (rawNext σ gs) k

theorem equivalent (σ : ι → Bool) (gs : Program ι) :
    (∃t,line source (seed σ gs) t=[]) ↔ ∃t,line source (evaluate σ gs) t=[] := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨gs.length+t,?_⟩
    rw [←continued,Nat.add_comm]
    exact blank _ t _ h
  rintro ⟨t,h⟩
  refine ⟨nextDate σ gs+t,?_⟩
  rw [continued,Nat.add_comm]
  exact blank _ t _ h

theorem survives {u : Word} (h : ∀t,line source u t≠[]) (σ : ι → Bool) (gs : Program ι)
    (e : evaluate σ gs=u) (t : Nat) : line source (seed σ gs) t≠[] := by
  intro f
  obtain ⟨s,r⟩ := (equivalent σ gs).mp ⟨t,f⟩
  rw [e] at r
  exact h s r

theorem thereafter {u : Word} (σ : ι → Bool) (gs : Program ι)
    (e : evaluate σ gs=u) (t : Nat) (l : u.length≤t) :
    line source (seed σ gs) (nextDate σ gs+(t-u.length))=line source u t := by
  have h : u.length=gs.length := by rw [←e,evaluate,List.length_map]
  rw [continued,e,←h,Nat.add_sub_of_le l]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
