import Rule30.QueueVetoFive

/-! After three quiet ticks a previously unknown station phase is
irrelevant. The very next reading after first contact must fail the
same continuously applied test. -/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

theorem immediate (h : Lower x b a) (f : First x b t) (l : 3≤t) :
    Onset (alarm x b) (t+1) := by
  have u := intact h f.2
  have r := u t (by omega)
  let k := a+(t+1-4)
  have wrap (w i : Nat) : clock (w+i)=clock (w%13+i) := by
    rw [clock,clock,Nat.mod_add_mod]
  have e : clock (k%13+3)=false := by
    rw [←wrap,show k+3=a+t by unfold k;omega]
    exact r.current.symm.trans f.1.1
  have table : ∀ q : Fin 13, clock (q.val+3)=false → ∀ p : Fin 13,
      (∀ i : Fin 4, clock (q.val+i.val)=clock (p.val+i.val)) →
      clock (q.val+4)=clock (p.val+4) := by decide +kernel
  refine ⟨⟨by omega,?_⟩,fun i v => safe (a:=a) (fun j z => u j (by omega))⟩
  rintro ⟨p,g⟩
  have good : ∀ i : Fin 4, clock (k%13+i.val)=clock (p.val+i.val) := by
    intro i
    have m := g ⟨i.val,by omega⟩
    dsimp only at m
    rw [(u _ (by omega)).current,←Nat.add_assoc,wrap] at m
    exact m
  have j := table ⟨k%13,by omega⟩ e p good
  have y := g ⟨4,by decide⟩
  dsimp only at y j
  rw [←wrap,show k+4=a+t+1 by unfold k;omega] at j
  rw [show t+1-4+4=t+1 by omega,run_add] at y
  have z : ∀ q : Fin 13, clock q.val=false →
      (word q.val).testBit 1≠clock (q.val+1) := by decide
  have m : clock ((a+t)%13)=false := by
    simpa only [clock,Nat.mod_mod] using r.current.symm.trans f.1.1
  apply z ⟨(a+t)%13,by omega⟩ m
  dsimp only
  rw [←wrap]
  exact (five r f.1 ⟨1,by decide⟩).symm.trans (y.trans j.symm)

end Rule30.QueueVeto.Contact
