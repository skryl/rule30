import Rule30.QueueVetoReach

/-! A second fixed spatial detector. It fires forty-seven ticks
after the first one, independent of the input or eastern suffix. -/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

def far (b : Int) : Detector := ⟨b-32,[false,true,false,true,false,true,false],by decide⟩

private theorem before (h : West x b a 26) : ¬(far b).fires x := by
  have e : ∀ p : Fin 13, ¬∀ i : Fin 7, ground p.val (32-i.val)=decide (i.val%2=1) :=
    by decide +kernel
  have g : ∀ i : Fin 7, (far b).pattern.get i=decide (i.val%2=1) := by
    change ∀ i : Fin 7, [false,true,false,true,false,true,false].get i=_
    decide
  intro q
  apply e ⟨a%13,by omega⟩
  intro i
  have f := q i
  rw [g,show (far b).start+↑i.val=b-↑(32-i.val:Nat) by change b-32+↑i.val=_;omega,
    h _ (by omega)] at f
  simpa only [ground,field,Nat.mod_mod] using f

private theorem attained (h : Way x b) : (far b).fires (run x 47) := by
  have e : ∀ i : Fin 7, i.val<6 → ground 7 (32-i.val)=(far b).pattern.get i := by
    change ∀ i : Fin 7, i.val<6 → ground 7 (32-i.val)=[false,true,false,true,false,true,false].get i
    decide +kernel
  intro i
  by_cases l : i.val<6
  · rw [show (far b).start+↑i.val=b-↑(32-i.val:Nat) by change b-32+↑i.val=_;omega,
      (release h).1 _ (by omega)]
    exact e i l
  have g : i=⟨6,by simp [far]⟩ := Fin.ext (by have := i.isLt;change i.val<7 at this;dsimp;omega)
  rw [g,show (far b).start+↑(⟨6,by simp [far]⟩ : Fin (far b).pattern.length).val=
    b-26+↑(0:Nat) by change b-32+↑(6:Nat)=_;omega,←(release h).2 0 (by decide)]
  rfl

theorem second (h : Lower x b a) (f : First x b t) :
    Onset (fun i => (far b).fires (run x i)) (t+lagAt x b a t+47) := by
  have u := forward h f
  have m := timing h f
  generalize e : t+lagAt x b a t=k at u m ⊢
  constructor
  · dsimp only
    rw [run_add x k]
    exact attained u
  intro i l
  by_cases z : i<k
  · have g := preserved (t:=i) h (fun j d => m.2 j (by omega))
    exact before (a:=a+i) (fun j d => g j (by omega))
  obtain ⟨j,rfl⟩ : ∃ j,i=k+j := ⟨i-k,by omega⟩
  dsimp only
  rw [run_add x k]
  exact before (still u _ (by omega))

theorem farCriterion (h : Lower x b a) : (sensor b).eventually x ↔ (far b).eventually x := by
  rw [←spatial h]
  constructor
  · rintro ⟨u,r⟩
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases l : ∃ i<u, hit (run x i) b
      · obtain ⟨i,j,g⟩ := l
        exact ih i j g
      exact ⟨_,(second h ⟨r,fun i j g => l ⟨i,j,g⟩⟩).1⟩
  rintro ⟨u,r⟩
  apply Classical.byContradiction
  intro g
  exact before (a:=a+u) (fun i _ => intact h (fun j _ d => g ⟨j,d⟩) u (Nat.le_refl u) i) r

end Rule30.QueueVeto.Contact
