import Rule30.QueueVetoStatic

/-! The first deviation supplies a new universal boundary. After
the first drop we can forget the sender and all cells to its east. -/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

def Way (x : Row) (b : Int) :=
  West x b 12 8 ∧ x (b-7)=false ∧ x (b-6)=true

theorem forward (h : Lower x b a) (f : First x b t) :
    Way (run x (t+lagAt x b a t)) b := by
  refine ⟨(depart h f).1,(timing h f).1.2.2,?_⟩
  rw [run_add,show b-6=b-7+1 by omega]
  exact (carried (forced (intact h f.2 _ (Nat.le_refl t)) f.1)).1

private def path : Nat → Nat × Nat
  | 0 => (68,0x896a26538f3f95bde)
  | i+1 => slice (path i)

private theorem follow (h : Way x b) (k : Nat) :
    Has (run x k) (b-73+↑k) (path k).1 (path k).2 := by
  induction k with
  | zero =>
    have bits : ∀ i : Fin 66,
        (0x896a26538f3f95bde:Nat).testBit i.val=ground 12 (73-i.val) := by decide +kernel
    intro i l
    change i<68 at l
    change (0x896a26538f3f95bde:Nat).testBit i=x (b-73+↑(0:Nat)+↑i)
    by_cases p : i<66
    · rw [show b-73+↑(0:Nat)+↑i=b-↑(73-i:Nat) by omega,h.1 _ (by omega)]
      exact bits ⟨i,p⟩
    by_cases z : i=66
    · rw [show b-73+↑(0:Nat)+↑i=b-7 by omega,h.2.1,z]
      decide
    rw [show b-73+↑(0:Nat)+↑i=b-6 by omega,h.2.2,show i=67 by omega]
    decide
  | succ k ih =>
    rw [run,path,show b-73+↑(k+1:Nat)=b-73+↑k+1 by omega]
    exact advance ih

private theorem deep (h : West x b a 26) : West (step x) b (a+1) 27 := by
  have r : Lower (step (lay b a 0)) b (a+1) := by
    apply (lower _ _ _).next
    rw [hit,top];simp
  intro i l
  rw [←r i,step,step,
    show b-↑i-1=b-↑(i+1:Nat) by omega,show b-↑i+1=b-↑(i-1:Nat) by omega,
    h _ (by omega),h _ (by omega),h _ (by omega),lower,lower,lower]

theorem still (h : Way x b) (k : Nat) (l : k<47) :
    West (run x k) b (12+k) 26 := by
  have e : ∀ i : Fin 47, 47-i.val<(path i.val).1 ∧
      (path i.val).2.testBit (47-i.val)=ground (12+i.val) 26 := by decide +kernel
  induction k with
  | zero => exact fun i d => h.1 i (by omega)
  | succ k ih =>
    intro i j
    by_cases z : i=26
    · obtain ⟨p,q⟩ := e ⟨k+1,l⟩
      rw [follow h (k+1) _ p] at q
      dsimp only at q
      rwa [z,show b-↑(26:Nat)=b-73+↑(k+1:Nat)+↑(47-(k+1):Nat) by omega]
    exact deep (ih (by omega)) i (by omega)

theorem release (h : Way x b) :
    West (run x 47) b 7 27 ∧ Has (run x 47) (b-26) 3 6 := by
  constructor
  · intro i l
    have g := deep (still h 46 (by decide)) i l
    exact g
  rw [show b-26=b-73+↑(47:Nat) by omega]
  exact (follow h 47).replace (by decide +kernel) (by decide +kernel)

end Rule30.QueueVeto.Contact
