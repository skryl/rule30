import Rule30.DoubleLiveRouteScalePass

/-!
An arbitrarily large number of strictly growing transfers on one
unmodified Rule 30 orbit, with one stationary halt word. The fast
program on input 2^L reaches active values

    2^L, (2p+1)·2^(L−1), …, (2p+1)^L.

The two physical input streams do not contain these successive
values. For fixed capacity all passes use the same unary data and
the same ruler works for every finite reload controller.
-/
namespace Rule30.Two.Scale
open Double.Live

def load (p : Nat) (v : List Bool) := board p v.length (v.count true) 0
def encoder (p : Nat) := encoding (load p)

variable {p m n k L : Nat} {Q : Type} {z : Row}

theorem input_load (p : Nat) (b : n≤m) : load p (Halve.input m n)=board p m n 0 := by
  simp [load,Halve.input,List.count_replicate,show n+(m-n)=m by omega]

theorem prepare (p : Nat) (b : n≤m) :
    Ready p m n ((encoder p).row (Halve.input m n)) := by
  rw [encoder,encoded,input_load p b]
  exact fits_seed _ _ _

theorem fixed_size (p : Nat) (b : n≤m) :
    (encoder p).start (Halve.input m n)= -↑(1+256*Halve.size (cap p m) : Nat) ∧
    ((encoder p).data (Halve.input m n)).length=3+256*Halve.size (cap p m) := by
  change (-(↑(load p (Halve.input m n)).radius : Int))=_ ∧ (load p (Halve.input m n)).patch.length=_
  rw [input_load p b,Job.size]
  simp [Job.radius,board]
  omega

def start (p : Nat) (tab : Table Q) (q : Q) (n : Nat) :=
  test p 0 (tab.choose q) q n 0 false

theorem initial (h : Ready p m n z) (b : n≤m) (tab : Table Q) (q : Q) :
    (simulation p tab).Rel (start p tab q n) z := by
  have a : At p m n 0 0 n 0 z :=
    ⟨h,b,Nat.zero_le _,Nat.zero_le _,n,by simp,by simp⟩
  have g : Rel p Q (start p tab q n) (run z (scan p m 0 0 0)) := .test a
  simpa only [simulation,scan,Halve.tick,Halve.point,Nat.mul_zero,Nat.add_zero,run] using g

theorem valid (p : Nat) (tab : Table Q) (q : Q) (b : n≤m) :
    (simulation p tab).Rel (start p tab q n) ((encoder p).row (Halve.input m n)) :=
  initial (prepare p b) b tab q

theorem at_tick (p : Nat) (b : n≤m) (t : Nat) :
    Halve.alarm.fires (run ((encoder p).row (Halve.input m n)) t) ↔
      ∃ k, Val n k ∧ k%2=0 ∧ t=endTick p m n k+59 :=
  (prepare p b).event b t

theorem classification (p : Nat) (tab : Table Q) (q : Q) (n : Nat) :
    Halts (step (program p tab)) (stopped (program p tab)) (start p tab q n) ↔
      ∃ k, Val n k ∧ k%2=0 := by
  rw [(simulation p tab).correct (valid p tab q (Nat.le_refl n))]
  constructor
  · rintro ⟨t,g⟩
    obtain ⟨k,v,u,_⟩ := (at_tick p (Nat.le_refl n) t).mp g
    exact ⟨k,v,u⟩
  rintro ⟨k,v,u⟩
  exact ⟨_,(at_tick p (Nat.le_refl n) _).mpr ⟨k,v,u,rfl⟩⟩

/-- One fixed finite program suffices for unbounded strict growth. -/
def fast : Table Unit := ⟨id,fun _ => true⟩

def amplitude (p L k : Nat) := base p^k*2^(L-k)

def count (p L : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => count p L j+((base p+2)*(amplitude p L j/2)+1)

theorem amp_pos (p L k : Nat) : 0<amplitude p L k :=
  Nat.mul_pos (Nat.pow_pos (base_pos p)) (Nat.pow_pos (by decide))

theorem growth (p : Nat) (l : k<L) :
    ∃ j, amplitude p L k=2*(j+1) ∧ amplitude p L (k+1)=base p*(j+1) := by
  obtain ⟨j,h⟩ : ∃ j, base p^k*2^(L-(k+1))=j+1 := by
    have g := Nat.mul_pos (Nat.pow_pos (n:=k) (base_pos p))
      (Nat.pow_pos (n:=L-(k+1)) (by decide : 0<2))
    exact ⟨_,(Nat.succ_pred_eq_of_pos g).symm⟩
  refine ⟨j,?_,?_⟩
  · rw [amplitude,show L-k=L-(k+1)+1 by omega,Nat.pow_succ,← h]
    ac_rfl
  rw [amplitude,Nat.pow_succ,← h]
  ac_rfl

theorem increasing (u : 0<p) (l : k<L) :
    amplitude p L k<amplitude p L (k+1) := by
  obtain ⟨j,h,g⟩ := growth p l
  rw [h,g]
  exact Nat.mul_lt_mul_of_pos_right (by unfold base;omega) (Nat.succ_pos _)

theorem reached (p : Nat) (l : k≤L) :
    iterateSource (step (program p fast)) (start p fast () (2^L)) (count p L k)=
      test p k true () (amplitude p L k) 0 false := by
  induction k with
  | zero => simp [count,iterateSource,start,fast,amplitude]
  | succ k ih =>
    obtain ⟨j,a,b⟩ := growth p (show k<L by omega)
    rw [count,then_more,ih (by omega),a,b,show 2*(j+1)/2=j+1 by omega]
    exact pass_source fast k j true ()

theorem pass_at (h : Ready p m (2^L) z) (b : 2^L≤m) (l : k≤L) :
    At p m (2^L) k k (amplitude p L k) 0 z := by
  have a : 0<2^L := Nat.pow_pos (by decide)
  refine ⟨h,b,Nat.le_trans l ((Nat.le_log2 (show m≠0 by omega)).mpr b),
    Nat.le_refl _,2^(L-k),?_,by simp [amplitude]⟩
  rw [← Nat.pow_add,Nat.add_sub_of_le l]

/-- Simultaneous source and physical checkpoints for every pass.
No row edit or reset is part of a turn. -/
theorem growing (h : Ready p m (2^L) z) (b : 2^L≤m) (l : k≤L) :
    Rel p Unit
      (iterateSource (step (program p fast)) (start p fast () (2^L)) (count p L k))
      (run z (scan p m k k 0)) := by
  rw [reached p l]
  exact .test (pass_at h b l)

theorem terminal (h : Ready p m (2^L) z) (b : 2^L≤m) (t : Nat) :
    Halve.alarm.fires (run z t) ↔ L%2=0 ∧ t=endTick p m (2^L) L+59 := by
  rw [h.event b]
  have v : Val (2^L) L := by simpa using (val_mul L 1).mpr rfl
  constructor
  · rintro ⟨i,a,g,e⟩
    rw [a.unique v] at g e
    exact ⟨g,e⟩
  exact fun ⟨g,e⟩ => ⟨L,v,g,e⟩

end Rule30.Two.Scale
