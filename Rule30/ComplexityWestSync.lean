import Rule30.ComplexityWestStart

/-!
Each high in column i erases the previous value in column i+1.
Once the first 401 columns are correct, at most 16 further ticks
per column suffice for the entire certified prefix to synchronize.
-/
namespace Rule30.Complexity.West.Wheel
open BlankCode

set_option Elab.async false
set_option maxHeartbeats 1800000

def Ready (k : Fin 16) (t i : Nat) :=
  rim (board k) (512+t) i=cell i (phase k+t)

theorem boundary (i : Nat) (h : i<2) (t : Nat) : cell i t=true := by
  have a : 16*i+t%16<32 := by omega
  have v := congrArg (fun x : Nat => x.testBit (16*i+t%16)) first
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true a,
    Bool.true_and] at v
  exact v

theorem edgeReady (k : Fin 16) (i : Nat) (h : i<2) (t : Nat) : Ready k t i := by
  induction t with
  | zero => exact start k i (by omega)
  | succ t ih =>
    unfold Ready at *
    rw [boundary i h] at ih
    have a : rim (board k) (512+t) (↑i-2)=false := by
      rw [describe _ _ _ (by omega),readAt,if_pos (by omega)]
    rw [boundary i h,←Nat.add_assoc,follow,a,ih]
    simp

theorem advanceReady {k : Fin 16} {i t : Nat} (l : 2≤i) (h : i<34861)
    (a : Ready k t (i-2)) (b : Ready k t (i-1))
    (f : Ready k t i ∨ cell (i-1) (phase k+t)=true) : Ready k (t+1) i := by
  unfold Ready at *
  rw [show (↑(i-2:Nat) : Int)=↑i-2 by omega] at a
  rw [show (↑(i-1:Nat) : Int)=↑i-1 by omega] at b
  rw [←Nat.add_assoc,←Nat.add_assoc,follow,evolves h l,a,b]
  rcases f with f|f
  · rw [f]
  · simp [f]

theorem initial (k : Fin 16) (t i : Nat) (h : i≤400) : Ready k t i := by
  induction t generalizing i with
  | zero => exact start k i h
  | succ t ih =>
    by_cases l : i<2
    · exact edgeReady k i l _
    exact advanceReady (by omega) (by omega) (ih _ (by omega))
      (ih _ (by omega)) (.inl (ih i h))

theorem extend (k : Fin 16) (n : Nat) (h : n≤34460) (t : Nat) (u : 16*n≤t)
    (i : Nat) (w : i≤400+n) : Ready k t i := by
  induction n generalizing i t with
  | zero => exact initial k t i w
  | succ n ih =>
    by_cases l : i≤400+n
    · exact ih (by omega) t (by omega) i l
    obtain ⟨d,a,b⟩ := high (i:=i-1) (by omega) (by omega) (phase k+16*n)
    rw [Nat.add_assoc] at b
    have step : ∀v, 16*n≤v → (Ready k v i ∨ cell (i-1) (phase k+v)=true) →
        Ready k (v+1) i := fun v r s =>
      advanceReady (by omega) (by omega) (ih (by omega) v r _ (by omega))
        (ih (by omega) v r _ (by omega)) s
    obtain ⟨j,rfl⟩ : ∃j, t=16*n+d+1+j := ⟨t-(16*n+d+1),by omega⟩
    clear u
    induction j with
    | zero => exact step _ (by omega) (.inr b)
    | succ j rec => exact step (16*n+d+1+j) (by omega) (.inl rec)

theorem four (f : Nat → Bool) :
    ∃i : Nat, i<34861 ∧ ∃d<16, ∀k : Fin 16, ∀n : Nat,
      run (board k) (551872+d+16*n) (↑i-↑(551872+d+16*n : Nat))=f k := by
  obtain ⟨i,l,d,m,g⟩ := lookup (c:=truth (fun v => f (phase v)) 16)
    (truthSmall _ 16)
  refine ⟨i,l,d,m,fun k n => ?_⟩
  have v := extend k 34460 (by decide) (16*34460+d+16*n) (by omega) i (by omega)
  unfold Ready rim at v
  rw [show 551872+d+16*n=512+(16*34460+d+16*n) by omega,v]
  have p : phase k<16 := Nat.mod_lt _ (by decide)
  rw [show cell i (phase k+(16*34460+d+16*n))=cell i (d+phase k) by
        unfold cell;rw [show (phase k+(16*34460+d+16*n))%16=(d+phase k)%16 by omega],
      g,Nat.mod_eq_of_lt p,truthBit _ p,invert k]

end Rule30.Complexity.West.Wheel
