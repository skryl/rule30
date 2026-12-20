import Rule30.BobbinLogicTailBoundaryBalanceWire

/-! On every command up to the report the two-key cut has count in
0..7. Each stage other than the variable 26-bit packet has a lower cap. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def Bounded (x : Cell) := ∃b u,x.queue=b::u ∧ within x.stage x.gauge b=true

theorem rowBound {i : PC} {s r : Token} {w : Word} (h : feed i s w=some r)
    (u : Word) (j : Nat) (l : j<w.length) :
    Bounded (run ⟨i,s,w++u⟩ j) := by
  induction w generalizing s j u with
  | nil => cases l
  | cons b w ih =>
    have c := allowed h
    cases j with
    | zero => exact ⟨b,_,rfl,c⟩
    | succ j =>
      rw [List.length_cons] at l
      rw [feed,if_pos c] at h
      have z := positive h (by omega)
      rw [run,List.cons_append,next,finish,if_neg z,List.append_assoc]
      exact ih h _ _ (by omega)

theorem safe {x : Machine} {n : Nat} (h : ∀i,i<n → Clear (after x i))
    (f : Valid (after x n)) (j : Nat) (l : j<time x (n+1)) :
    Bounded (run (enter x) j) := by
  induction n with
  | zero =>
    rw [time,time,Nat.zero_add] at l
    have c := rowBound f.1 [] j l
    rw [List.append_nil] at c
    exact c
  | succ n ih =>
    by_cases g : j<time x (n+1)
    · exact ih (fun i v => h i (by omega)) (h n (by omega)).1 g
    rw [time] at l
    rw [show j=time x (n+1)+(j-time x (n+1)) by omega,run.add,(quiet h).1]
    have c := rowBound f.1 [] (j-time x (n+1)) (by omega)
    rw [List.append_nil] at c
    exact c

theorem bound (k m : Nat) (r : m%5≠0) :
    let x := load (5^k*m)
    ∀j,j<time x (9*k+2) → Bounded (run (enter x) j) := by
  have p : 0<m := by omega
  obtain ⟨h,a⟩ := loaded (5^k*m) (Nat.mul_pos (Nat.pow_pos (by decide)) p)
  have b := ends r (rounds p k h)
  rw [←after.add] at b
  exact safe (n:=9*k+1) (fun j l => cycles p k a h j (by omega)) b.1

theorem range {x : Cell} (h : Bounded x) (l : Live x.stage x.gauge) :
    ∃b u, x.queue=b::u ∧
      let r := move x.stage x.gauge b
      r.count≤limit x.stage ∧ r.count≤7 ∧
      (r.count=0 ∨ x.stage≠1 → pair r=(false,false)) := by
  obtain ⟨b,u,e,c⟩ := h
  have z : ∀i : PC,limit i≤7 := by decide
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at c
  refine ⟨b,u,e,c.2,Nat.le_trans c.2 (z _),?_⟩
  intro a
  rcases a with g|g
  · simp [pair,exhausted l g]
  · have f : x.gauge.odd=false := Bool.eq_false_iff.mpr (fun t => g (l.2 t))
    simp [pair,move,g,f]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
