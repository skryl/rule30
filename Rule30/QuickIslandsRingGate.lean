import Rule30.QuickIslandsRingField

/-! Entry to the repeating high readout from a low state by
changing site three. The current row remains silent. -/
namespace Rule30.Quick.Islands.Ring
open Decade (packed)

def Gate (v : Bool) (t : Nat) (x : Row) :=
  ∃ z,(states v (offset t)).Holds z ∧ x=packed (atTime t) z

variable {v : Bool} {x : Row} {t : Nat}

theorem gated (h : State terminal v x) (t : Nat) : Gate v t (run x t) := by
  obtain ⟨z,a,rfl⟩ := h
  exact ⟨_,holds a t,evolve a t⟩

theorem Gate.next (h : Gate v t x) : Gate v (t+1) (Rule30.step x) := by
  obtain ⟨z,a,rfl⟩ := h
  obtain ⟨y,b⟩ := advance a (routes v t)
  exact ⟨_,b,by rw [←follows t,Decade.one _ _ _ y]⟩

theorem Gate.runs (h : Gate v t x) (j : Nat) : Gate v (t+j) (run x j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.next

theorem Gate.report (h : Gate v t x) : watch.fires x ↔ v=true ∧ signal t := by
  obtain ⟨z,⟨j,e⟩,rfl⟩ := h
  have a := (routes v t).1
  have b : 32∣2^(states v (offset t)).width := Nat.pow_dvd_pow (2:Nat) a
  rw [watch,Seven.Mixer.fires,←Nat.mod_mod_of_dvd _ b,e,←reduced t]
  exact alarm v ⟨_,small t⟩ j

def alter (x : Row) (i : Int) : Row := fun j => if j=i then !(x j) else x j

theorem alteration (r : Decade.Rail) (z : Nat) :
    alter (packed r z) 3=packed r (z ^^^ 4) := by
  funext i
  by_cases a : i≤0
  · obtain ⟨k,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [alter,if_neg (by omega),Decade.west,Decade.west]
  obtain ⟨k,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [alter,Decade.east,Decade.east,Nat.testBit_xor,show 4=2^2 by decide,Nat.testBit_two_pow]
  by_cases e : k=2
  · subst k;simp
  simp [e,show (1:Int)+↑k≠3 by omega,Ne.symm e]

set_option maxRecDepth 8000 in
private theorem high : ∀ i : Fin (states false 38).box.size,
    let z := (states false 38).box.get i.val ^^^ 4
    z%32≠16 ∧ Decade.Matches (drive 38) z ∧
    let j := Lifetime.index 0x2850a142850a142850a i.val
    j<(states true 39).box.size ∧
      Watched.tick (drive 38).1 z%1024=(states true 39).box.get j := by
  decide +kernel

private theorem inject {z : Nat} (g : (states false 38).Holds z) :
    (z ^^^ 4)%32≠16 ∧ Decade.Matches (drive 38) (z ^^^ 4) ∧
    (states true 39).Holds (Watched.tick (drive 38).1 (z ^^^ 4)) := by
  obtain ⟨i,e⟩ := g
  have a : Agree (z ^^^ 4) ((states false 38).box.get i.val ^^^ 4) 13 := by
    intro j l
    rw [Nat.testBit_xor,Nat.testBit_xor,Agree.truncate z 13 j l]
    change z%2^13=_ at e
    rw [e]
  obtain ⟨m,p,j,q⟩ := high i
  have b := Twenty.equal_mod (show Agree _ _ 5 from fun j l => a j (by omega))
  have c := Twenty.equal_mod ((show Agree _ _ (10+1) from fun j l => a j (by omega)).tick (drive 38).1)
  refine ⟨?_,?_,⟨_,j⟩,c.trans q⟩
  · exact fun y => m (b.symm.trans y)
  rwa [Decade.Matches,a 0 (by decide)]

theorem Gate.raise (h : Gate false t x) (l : offset t=38) :
    ¬watch.fires (alter x 3) ∧ Gate true (t+1) (Rule30.step (alter x 3)) := by
  obtain ⟨z,g,rfl⟩ := h
  rw [l] at g
  obtain ⟨a,b,c⟩ := inject g
  have d := command t
  rw [l] at d
  rw [d] at b c
  rw [alteration,watch,Seven.Mixer.fires]
  refine ⟨a,Watched.tick (drive t).1 (z ^^^ 4),?_,?_⟩
  · rw [succ,l];exact c
  rw [←follows t,Decade.one _ _ _ b]

end Rule30.Quick.Islands.Ring
