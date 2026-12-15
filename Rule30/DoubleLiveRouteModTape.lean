import Rule30.DoubleLiveRouteModMap

/-!
One stripe pair per grid position. The first bit at a contact
reports either the next rate or the final decision. The next
fixed block of first bits gives a one-hot code for the next state.
Second bits veto false alarms on every pass and at all other ticks.
-/
namespace Rule30.Two.Scale.Modular
open Double.Live

def gate (a : Code) (k : Nat) (i : Address a) : Bool :=
  let q := (atlas a k i).2
  let v := output a k i
  if i.val%2=1 then a.accept q v else a.fast (a.reload q v)

def pattern (a : Code) (m : Nat) : Stripes.Pattern := fun k j =>
  let s := stretch (power a) m
  let i := address a (j/s/2^k)
  if j%s=0 then gate a k i
  else decide (j%s=(a.reload (atlas a k i).2 (output a k i)).val+1)

def board (a : Code) (m n w : Nat) :=
  Stripes.board (power a) (pattern a m) m n w

structure Ready (a : Code) (m n : Nat) (z : Row) : Prop where
  row : Stripes.Ready (power a) (pattern a m) m n z
  fit : n<m
  room : a.states+1≤m

def signal (z : Row) := run z 58 1
def lamp (a : Code) (z : Row) (i : Key a) := run z (128*(i.val+1)+58) 1
def decoder (a : Code) (z : Row) : Key a :=
  ((List.finRange (a.states+1)).find? (lamp a z)).getD a.initial

variable {a : Code} {m n k d y t : Nat} {z : Row}

theorem decode {q : Key a} (h : ∀ i, lamp a z i=decide (i=q)) : decoder a z=q := by
  rw [decoder]
  cases g : (List.finRange (a.states+1)).find? (lamp a z) with
  | none =>
    have mem : q∈List.finRange (a.states+1) := by
      exact List.mem_iff_getElem.mpr ⟨q.val,by simp,by simp⟩
    exact False.elim (List.find?_eq_none.mp g q mem (by simp [h]))
  | some i =>
    exact of_decide_eq_true ((h i).symm.trans (List.find?_some g))

theorem Ready.bounds (b : Ready a m n z) :
    a.states+1<stretch (power a) m ∧
      size (power a) m n+stretch (power a) m≤cap (power a) m := by
  refine ⟨Nat.lt_of_le_of_lt b.room (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_left (show 2≤base (power a) by unfold base power;omega) _)),?_⟩
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_succ _ n).symm) (Nat.mul_le_mul_left _ b.fit)

theorem Ready.event (b : Ready a m n z) (t : Nat) :
    Halve.alarm.fires (run z t) ↔ ∃ k, Val n k ∧
      gate a k (address a (n/2^k))=true ∧ t=endTick (power a) m n k+59 := by
  rw [Stripes.Ready.event b.row (Nat.le_of_lt b.fit)]
  simp only [pattern,size,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (long _ _),if_true]

theorem Ready.signal (b : Ready a m n z) (l : k≤m.log2) (e : n=2^k*d) :
    Modular.signal (run z (endTick (power a) m n k))=gate a k (address a d) := by
  rw [Modular.signal,← run_add,endTick,
    Stripes.Ready.tap b.row (fits _ (Nat.le_of_lt b.fit)) l]
  simp only [pattern,size,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (long _ _),if_true,
    e,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<2))]

theorem Ready.lamp (b : Ready a m n z) (l : k≤m.log2) (e : n=2^k*d) (i : Key a) :
    Modular.lamp a (run z (endTick (power a) m n k)) i=
      decide (i=a.reload (key a k d) (phase a (mass a k d/2))) := by
  obtain ⟨u,v⟩ := b.bounds
  have j := i.isLt
  have g : i.val+1<stretch (power a) m := by omega
  have f : size (power a) m n+(i.val+1)≤cap (power a) m := by omega
  have t : endTick (power a) m n k+128*(i.val+1)=
      Halve.tick (cap (power a) m) k (size (power a) m n+(i.val+1)) := by
    unfold endTick Halve.tick Halve.point;omega
  rw [Modular.lamp,← run_add,← Nat.add_assoc,t,Stripes.Ready.tap b.row f l,pattern]
  simp only [size,Nat.mul_add_mod,Nat.mod_eq_of_lt g,Nat.mul_add_div (long _ _),
    Nat.div_eq_of_lt g,Nat.add_zero,e,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<2)),
    Nat.succ_ne_zero,if_false,output_eq,key,Nat.add_right_cancel_iff,Fin.val_inj]

theorem Ready.decoder (b : Ready a m n z) (l : k≤m.log2) (e : n=2^k*d) :
    Modular.decoder a (run z (endTick (power a) m n k))=
      a.reload (key a k d) (phase a (mass a k d/2)) :=
  decode (b.lamp l e)

theorem Ready.window (b : Ready a m n z) (k : Nat) :
    endTick (power a) m n k+(128*(a.states+1)+58)<
      Halve.tick (cap (power a) m) (k+1) 0 := by
  obtain ⟨u,v⟩ := b.bounds
  unfold endTick Halve.tick Halve.point Halve.width
  rw [Nat.mul_succ _ k]
  omega

theorem gate_even (e : mass a k d=2*y) :
    gate a k (address a d)=a.fast (a.reload (key a k d) (phase a y)) := by
  have h := parity a k d
  rw [e] at h
  have b : (address a d).val%2≠1 := by
    simp [address,Nat.mod_mul_right_mod];omega
  simp only [gate,b,if_false,output_eq,e,Nat.mul_div_cancel_left _ (by decide : 0<2),key]

theorem gate_odd (e : mass a k d=2*y+1) :
    gate a k (address a d)=a.accept (key a k d) (phase a y) := by
  have h := parity a k d
  rw [e] at h
  have b : (address a d).val%2=1 := by
    simp [address,Nat.mod_mul_right_mod];omega
  simp only [gate,b,if_true,output_eq,e,show (2*y+1)/2=y by omega,key]

end Rule30.Two.Scale.Modular
