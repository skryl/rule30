import Rule30.QueueVetoAlarm

/-!
A station needs only five successive readings at one site to recognize
*any* first contact, even at initialization. No clock phase or initial
dwell time is supplied to the test.
-/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

def Normal (x : Row) (b : Int) (u : Nat) :=
  ∃ p : Fin 13, ∀ i : Fin 5, run x (u+i.val) b=clock (p.val+i.val)

def alarm (x : Row) (b : Int) (u : Nat) := 4≤u ∧ ¬Normal x b (u-4)

private theorem wrap (k i : Nat) : clock (k+i)=clock (k%13+i) := by
  rw [clock,clock,Nat.mod_add_mod]

theorem safe (h : Intact x b a t) : ¬alarm x b t := by
  rintro ⟨l,g⟩
  apply g
  refine ⟨⟨(a+(t-4))%13,by omega⟩,?_⟩
  intro i
  rw [(h _ (by omega)).current,←Nat.add_assoc]
  exact wrap ..

theorem detected (h : Lower x b a) (f : First x b t) : alarm x b (t+4) := by
  have u := intact h f.2 t (by omega)
  have e : clock ((a+t)%13)=false := by
    simpa only [clock,Nat.mod_mod] using u.current.symm.trans f.1.1
  have table : ∀ q : Fin 13, clock q.val=false → ∀ p : Fin 13,
      ¬∀ i : Fin 5, (word q.val).testBit i.val=clock (p.val+i.val) := by decide +kernel
  refine ⟨by omega,?_⟩
  rw [Nat.add_sub_cancel]
  rintro ⟨p,g⟩
  apply table ⟨(a+t)%13,by omega⟩ e p
  intro i
  specialize g i
  rw [run_add,five u f.1 i] at g
  exact g

theorem criterion (h : Lower x b a) :
    (∃ t, hit (run x t) b) ↔ ∃ u, alarm x b u := by
  constructor
  · rintro ⟨u,r⟩
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases l : ∃ i<u, hit (run x i) b
      · obtain ⟨i,j,g⟩ := l
        exact ih i j g
      exact ⟨u+4,detected h ⟨r,fun i j g => l ⟨i,j,g⟩⟩⟩
  rintro ⟨u,r⟩
  apply Classical.byContradiction
  intro s
  exact safe (intact h (fun i _ k => s ⟨i,k⟩)) r

end Rule30.QueueVeto.Contact
