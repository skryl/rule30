import Rule30.QuickLibrarySteerEncode

/-!
A halt detector at a single physical site for the steering word.
Read 1, 0, 0 at times t, t+1, t+11. All t are eligible, including 0.
The westbound marker must create a match, for any cells behind it.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Signal
open Packet Plan.Packed

def matchAt (x : Row) (t : Nat) : Prop :=
  run x t 0 = true ∧ run x (t+1) 0 = false ∧ run x (t+11) 0 = false

def heard (x : Row) : Prop := ∃ t, matchAt x t

variable {x : Row} {j : Int} {w t n a : Nat}

theorem delay (s t : Nat) :
    matchAt x (s+t) ↔ matchAt (run x s) t := by
  simp only [matchAt, Nat.add_assoc, run_add x s]

private def keep (n a : Nat) :=
  n - (if a.testBit (n-1) then 1 else 2)

/-- A high right endpoint masks the first unknown cell. -/
private theorem tick (h : Has x j n a) :
    Has (step x) (j+1) (keep n a) (update 1 a) := by
  intro i hi
  unfold keep at hi
  have len : i+1<n := by split at hi <;> omega
  have eq := update_bit (L:=1) (i:=i) (j:=0) a
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at eq
  rw [eq,step,show j+1+↑i-1=j+↑i by omega,
    show j+1+↑i+1=j+↑(i+2) by omega,show j+1+↑i=j+↑(i+1) by omega]
  rw [←h i (by omega),←h (i+1) len]
  by_cases more : i+2<n
  · rw [h (i+2) more]
  have high : a.testBit (i+1)=true := by
    rw [show i+1=n-1 by omega]
    split at hi
    · assumption
    · omega
  simp [localRule,high]

private def rail : Nat := 0x30b398ecce7693b9c9

private def track : Nat → Nat × Nat
  | 0 => (76,join 1 72 rail 8)
  | t+1 =>
    let r := track t
    (keep r.1 r.2, update 1 r.2)

private theorem plateBits : ∀ i : Fin 72,
    rail.testBit i.val=base (↑i.val-72) := by decide +kernel

private theorem moving (h : Present x j false) (t : Nat) :
    Has (run x t) (j-72+↑t) (track t).1 (track t).2 := by
  induction t with
  | zero =>
    have lo : Has x (j-72) 72 rail := by
      intro i hi
      rw [h.below _ (by omega),wall,show j-72+↑i-j=↑i-72 by omega]
      exact plateBits ⟨i,hi⟩
    have head : Has x (j-72+↑(72:Nat)) 4 8 := by
      rw [show j-72+↑(72:Nat)=j by omega]
      exact h.window
    simp only [Int.natCast_zero,Int.add_zero,run]
    exact lo.append head
  | succ t ih =>
    rw [show j-72+↑(t+1)=j-72+↑t+1 by omega,run]
    exact tick ih

private def atOrigin (d t : Nat) (b : Bool) :=
  decide (d+t≤72 ∧ 72-d-t<(track t).1 ∧ (track t).2.testBit (72-d-t)=b)

private theorem sample {d : Nat} {b : Bool} (h : Present x (↑d) false)
    (ok : atOrigin d t b=true) : run x t 0=b := by
  obtain ⟨fit,room,eq⟩ := of_decide_eq_true ok
  have h' := moving h t (72-d-t) room
  rw [show (↑d:Int)-72+↑t+↑(72-d-t:Nat)=0 by omega] at h'
  exact h'.symm.trans eq

private def date (i : Nat) : Nat :=
  [6,4,4,2,12,15,16,14,14,12,13,16,17,18,31,25,37,29,30][i]?.getD 0

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem crossing : ∀ i : Fin 19,
    let d := i.val+3
    let t := date i.val
    t≤37 ∧ atOrigin d t true=true ∧ atOrigin d (t+1) false=true ∧
      atOrigin d (t+11) false=true := by decide +kernel

/-- The certificate covers 19 consecutive distances. Each further period
moves the westbound marker 19 sites closer. -/
theorem arrives (h : Present x j false) (far : 3≤j) :
    ∃ t≤65*((j-3).toNat/19)+37, matchAt x t := by
  let k := (j-3).toNat/19
  let i : Fin 19 := ⟨(j-3).toNat%19,by omega⟩
  have q := h.repeat k
  change Present (run x (65*k)) (j+(-19)*↑k) false at q
  rw [show j+(-19)*↑k=↑(i.val+3:Nat) by simp only [k,i]; omega] at q
  obtain ⟨le,h₀,h₁,h₂⟩ := crossing i
  exact ⟨65*k+date i.val, by change _ ≤ 65*k+37; omega, (delay _ _).mpr
    ⟨sample q h₀,sample q h₁,sample q h₂⟩⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Signal
