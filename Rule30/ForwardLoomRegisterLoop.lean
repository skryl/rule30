import Rule30.ForwardLoomRegister
import Rule30.CompassQueueFlarePort

/-! Every miss returns the register. A qualified request causes
release after exactly two rounds, for every upper continuation. -/
namespace Rule30.ForwardLoom.Register
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit words_equal)
open Center.Reverse (word short)

def accepted (x : Row) (n j : Nat) := request (run x (11*j)) n

def First (x : Row) (n j : Nat) :=
  accepted x n j ∧ ∀ i<j, ¬accepted x n i

variable {x : Row} {n j k t : Nat}

theorem gate (x : Row) (n : Nat) :
    request x n ↔ word x (site n+11) 2=0 ∧ x (site n+13)=true := by
  rw [request,send,bits,sample,letter]
  have a : ∀ b c d e f : Bool,
      (b.toNat+2*c.toNat+4*d.toNat+8*e.toNat+16*f.toNat)%2=1 ↔ b=true := by decide
  rw [a]

theorem Call.launch (h : Call x n) : word (run x 11) (site n) 4=0 := by
  let y := word x (site n) 15
  have g : y%2048=376 := (clip x _ (by decide : 11≤15)).trans h.2
  have e : y<32768 := short ..
  have f : y=376+2048*(y/2048) := by omega
  have c : ∀ i : Fin 16, Rounds.cycle (376+2048*i.val)%16=0 := by decide +kernel
  have z := c ⟨y/2048,by omega⟩
  dsimp only at z
  rw [←f] at z
  have p := Rounds.armed n (y:=y) (by omega)
  rw [←z,←Rounds.reading p (Rounds.initial n y)]
  apply words_equal
  intro i hi
  apply light_cone
  intro r _ hr
  by_cases u : r<site n
  · rw [h.1 _ u,p.1 _ u]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,r=site n+↑k := ⟨(r-site n).toNat,by omega⟩
  rw [Rounds.initial n y k,word_bit _ _ (by omega)]

theorem recur (h : Ready x n) (b : ∀ i<k, ¬accepted x n i) :
    Ready (run x (11*k)) n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact ((changed (ih (fun i hi => b i (by omega)))).2 (b k (by omega))).1

theorem writes (h : Ready x n) (b : ∀ i≤k, ¬accepted x n i) :
    state (run x (11*(k+1))) n=
      update (state (run x (11*k)) n) (sample (run x (11*k)) n) := by
  rw [Nat.mul_succ,run_add]
  exact ((changed (recur h (fun i hi => b i (by omega)))).2 (b _ (by omega))).2

theorem after (h : Ready x n) (b : First x n k) : Call (run x (11*(k+1))) n := by
  rw [Nat.mul_succ,run_add]
  exact (changed (recur h b.2)).1 b.1

theorem released (h : Ready x n) (b : First x n k) :
    onset x (site n) (k+2) := by
  have a := after h b
  constructor
  · rw [release,Nat.mul_succ,run_add,a.launch]
    decide
  intro j hj g
  by_cases r : j≤k
  · exact g (recur h (k:=j) (fun i hi => b.2 i (by omega))).armed.2
  rw [show j=k+1 by omega] at g
  exact g a.armed.2

theorem First.report (h : Ready x n) (b : First x n k) :
    first x (11*k+22+flightTime n) := by
  rw [show 11*k+22=11*(k+2) by omega]
  exact h.armed.report (released h b)

theorem heard (h : Ready x n) : rings x ↔ ∃ k, accepted x n k := by
  constructor
  · intro f
    obtain ⟨j,g⟩ := h.armed.detector.mp f
    apply Classical.byContradiction
    intro no
    exact g (recur h (k:=j) (fun i _ z => no ⟨i,z⟩)).armed.2
  rintro ⟨j,f⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases b : ∃ k<j,accepted x n k
    · obtain ⟨k,q,r⟩ := b
      exact ih k q r
    exact (First.report h (k:=j) ⟨f,fun i hi z => b ⟨i,hi,z⟩⟩).rings

theorem exact (h : Ready x n) (t : Nat) :
    first x t ↔ ∃ k, First x n k ∧ t=11*k+22+flightTime n := by
  constructor
  · intro f
    obtain ⟨j,g⟩ := (heard h).mp f.rings
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases b : ∃ k<j,accepted x n k
      · obtain ⟨k,q,r⟩ := b
        exact ih k q r
      have u : First x n j := ⟨g,fun i hi z => b ⟨i,hi,z⟩⟩
      exact ⟨j,u,f.unique (First.report h u)⟩
  rintro ⟨k,b,rfl⟩
  exact First.report h b

end Rule30.ForwardLoom.Register
