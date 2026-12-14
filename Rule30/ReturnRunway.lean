import Rule30.QuietReturn

/-!
The alarm remains quiet throughout an arbitrary earlier computation.
Each backward tick through the period-14 material loses a margin of
sixteen sites. Only the row at the handoff needs a hypothesis.
-/
namespace Rule30.FastReturn
open Motion ReturnMemory Center Center.Reverse Center.Masks

private def slab (p : Nat) := word (fun i => ether (p+27-i.toNat)) 0 16

set_option maxRecDepth 6000 in
private theorem undo : ∀ p : Fin 14, ∀ e : Fin 4,
    (invert (slab p.val) e.val 16).testBit 0=ether (p.val+9) := by decide +kernel

variable {x : Row} {m d h : Nat} {b : Bool}

def Strip (x : Row) (m d : Nat) := ∀ i : Nat, 105+16*d≤i → i<16*m+10 →
  x (6*(m:Int)-i)=ether (i+9*d)

theorem Ready.strip (p : Ready x (m+1) b) : Strip x m 0 := by
  have a := trace p.data p.left (show 0<10 by decide)
  rw [run,show 6*↑(m+1:Nat)-6=6*(m:Int) by omega] at a
  intro i lo hi
  rw [a,(wave m 0 (by decide)) _ hi]
  exact periodic i (by omega)

private theorem recover (x : Row) (j : Int) (p : Fin 14)
    (same : word (step x) (j+1) 16=slab p.val) : x j=ether (p.val+9) := by
  have v := undo p ⟨word x (j+↑(16:Nat)) 2,short _ _ 2⟩
  rw [←same,invert_ok,word_bit _ _ (show 0<16+2 by decide)] at v
  simpa only [Int.natCast_zero,Int.add_zero] using v

private theorem word_eq (x y : Row) (j l : Int) (n : Nat)
    (h : ∀ k : Nat, k<n → x (j+k)=y (l+k)) : word x j n=word y l n := by
  induction n generalizing j l with
  | zero => rfl
  | succ n ih =>
    have e : x j=y l := by simpa using h 0 (by omega)
    rw [word,word,e,ih (j+1) (l+1)]
    intro k hk
    rw [show j+1+↑k=j+↑(k+1:Nat) by omega,show l+1+↑k=l+↑(k+1:Nat) by omega]
    exact h _ (by omega)

private theorem recover_bits (x : Row) (j : Int) (p : Nat) (hp : p<14)
    (same : ∀ k : Nat, k<16 → step x (j+1+k)=ether (p+27-(0+(k:Int)).toNat)) :
    x j=ether (p+9) := by
  exact recover x j ⟨p,hp⟩ (word_eq _ _ _ _ _ same)

theorem Strip.prev (p : Strip (step x) m d) : Strip x m (d+1) := by
  intro i lo hi
  let j := 6*(m:Int)-i
  let phase := (i+9*d)%14
  have same : ∀ k : Nat, k<16 → step x (j+1+k)=ether (phase+27-(0+(k:Int)).toNat) := by
    intro k hk
    rw [show j+1+↑k=6*(m:Int)-↑(i-1-k:Nat) by unfold j;omega,
      p _ (by omega) (by omega)]
    rw [ether,ether]
    congr 1
    unfold phase
    omega
  have v := recover_bits x j phase (by unfold phase;omega) same
  change x j=_
  rw [v,ether,ether]
  congr 1
  unfold phase
  omega

theorem Strip.past (p : Strip (run x d) m 0) : Strip x m d := by
  induction d generalizing x with
  | zero => exact p
  | succ d ih =>
    rw [Nat.add_comm,run_add] at p
    exact (ih p).prev

theorem Strip.silent (p : Strip x m d) (room : 3*d+18≤m) : ¬alarm.fires x := by
  intro a
  apply distinct (6*m+9*d) 0 (by decide)
  intro i
  have s := p (6*m+i.val) (by omega) (by omega)
  rw [show 6*(m:Int)-↑(6*m+i.val:Nat)= -(i.val:Int) by omega,
    show 6*m+i.val+9*d=6*m+9*d+i.val by omega] at s
  rw [periodic _ (by omega),←s]
  exact (alarm_iff.mp a).1 i

/-- The prehandoff orbit can be arbitrary, subject only to landing
on this receiver at the specified time. -/
theorem handoff (p : Ready (run x h) (m+1) b) (room : 3*h+18≤m) (t : Nat) :
    alarm.fires (run x t) ↔
      h+10*(m+1)≤t ∧ (t-(h+10*(m+1)))%17=0 ∧ b=true := by
  by_cases ht : t<h
  · have z := p.strip
    rw [←Nat.add_sub_of_le (Nat.le_of_lt ht),run_add] at z
    simp [z.past.silent (by omega),show ¬h+10*(m+1)≤t by omega]
  have r := p.reports (t-h)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt ht),
    show 10*(m+1)≤t-h ↔ h+10*(m+1)≤t by omega,Nat.sub_sub] at r
  exact r

end Rule30.FastReturn
