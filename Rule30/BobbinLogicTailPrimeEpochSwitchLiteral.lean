import Rule30.BobbinLogicTailPrimeEpochSwitchFork

/-!
For every rank and every earlier decision word, one literal cell can
select the next hold or flip. The two initial rows differ only there.
All cells from the target onwards are free. At the gate the physical
value of that very cell, up to a fixed polarity, controls the write.
The other sites in its block may have evolved differently by then.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def put (s : Tape) (j : Nat) (b : Bool) : Tape := fun k => if k=j then b else s k

private def cross (s t : Tape) (n : Nat) : Tape := fun k => if k<n then s k else t k

variable {s a b : Tape} {i j k m n d : Nat} {R : Nat → Nat}

private theorem varies (f : Nat → Bool) (l : m≤n) (e : f m≠f n) :
    ∃j,m≤j ∧ j<n ∧ f j≠f (j+1) := by
  induction l with
  | refl => exact False.elim (e rfl)
  | @step k l ih =>
    by_cases h : f k=f (k+1)
    · obtain ⟨j,x,y,w⟩ := ih (by rwa [h])
      exact ⟨j,x,by omega,w⟩
    exact ⟨k,l,by omega,h⟩

/-- Interpolate between two loads one literal at a time. -/
private theorem sensitive (g : Tape → Bool) (h : Same m a b) (l : m≤n)
    (e : g a≠g b) (f : ∀x y,Same n x y → g x=g y) :
    ∃j c,m≤j ∧ j<n ∧ Same m c a ∧ g (put c j false)≠g (put c j true) := by
  have lo : cross a b m=b := by
    funext i
    unfold cross
    split
    · exact h _ ‹_›
    rfl
  have hi := f (cross a b n) a (fun _ v => if_pos v)
  have u : g (cross a b m)≠g (cross a b n) := by rw [lo,hi];exact e.symm
  obtain ⟨j,p,q,r⟩ := varies (fun k => g (cross a b k)) l u
  refine ⟨j,cross a b j,p,q,fun i v => if_pos (by omega),?_⟩
  have z : cross a b j=put (cross a b j) j (b j) := by
    funext i
    by_cases a : i=j <;> simp [put,cross,a]
  have w : cross a b (j+1)=put (cross a b j) j (a j) := by
    funext i
    by_cases a : i=j
    · subst i;simp [put,cross]
    simp [put,cross,a,show i<j+1 ↔ i<j by omega]
  rw [z,w] at r
  exact (show ∀x y : Bool,∀f : Bool → Bool,f x≠f y → f false≠f true
    by intro x y f;cases x <;> cases y <;> simp [Ne,eq_comm]) _ _ (fun v => g (put (cross a b j) j v)) r

def literal (s : Tape) (j n : Nat) (v : Bool) (tail : Tape) := cut (put s j v) n tail

/-- A finite prefix with a single literal input. -/
structure Port (R : Nat → Nat) (i : Nat) (u : Nat → Bool) (s : Tape) (j : Nat) : Prop where
  lo : R i≤j
  hi : j<R (i+1)
  init : read s=initial false
  past : Chain.Past (bank s R) i 0 u
  distinguishes : Chain.changed (bank (put s j false) R) i 0≠
    Chain.changed (bank (put s j true) R) i 0

theorem Tower.port (h : Tower s d R) (i : Nat) (u : Nat → Bool) :
    ∃j c,Port R i u c j := by
  obtain ⟨q,_,e⟩ := h.encode i u
  have v (j : Nat) (l : j<i) :
      Chain.changed (bank s R) j q=Chain.changed (bank s R) j (q+2^i) :=
    ((Chain.decisions h.digits).cycle l q).symm
  have a := h.compatible i q (q+2^i) v
  let g := fun x => Chain.changed (bank x R) i 0
  have b : g (program s q)≠g (program s (q+2^i)) := by
    unfold g
    rw [program_change,program_change]
    exact (Chain.decisions h.digits i q).symm
  obtain ⟨j,c,l,r,p,w⟩ := sensitive g a (Nat.le_of_lt (h.grows i)) b
    (fun _ _ y => h.change_same (Nat.lt_succ_self i) y 0)
  have z := h.order (Nat.zero_le i)
  rw [h.low] at z
  refine ⟨j,c,l,r,(read_same (fun m t => p m (by omega))).trans (h.reset q),?_,w⟩
  intro k t
  exact (h.change_same t p 0).trans ((program_change _ _ _ _).trans (e k t))

variable {u : Nat → Bool}

theorem literal_value (c tail : Tape) (v : Bool) (h : j<n) :
    literal c j n v tail j=v := by simp [literal,put,cut,h]

theorem literal_prefix (c tail : Tape) (v : Bool) (h : j<n) :
    Same j (literal c j n v tail) c := by
  intro k l
  simp [literal,put,cut,Nat.lt_trans l h,Nat.ne_of_lt l]

theorem generated (e : Same j a b) (t : Nat) :
    data false a t j=(a j ^^ (b j ^^ data false b t j)) := by
  have f := toggle_same e 0 t
  rw [show data false a 0=a from start false a,show data false b 0=b from start false b] at f
  exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → b=(a ^^ (c ^^ d)) by decide) _ _ _ _ f

/-- Fixing the history fixes the two polarities. Neither depends
    on the literal value or any bit from the target onwards. -/
theorem Tower.select (h : Tower s d R) (p : Port R i u a j) :
    ∃phase sign : Bool,∀v tail,
      let n := R (i+1)
      let w := literal a j n v tail
      let x := atGate w 0 i
      let y := atGate w 0 (i+1)
      read w=initial false ∧ w j=v ∧ (∀k,w (n+k)=tail k) ∧
      Chain.Past (bank w R) i 0 u ∧
      x j=(v ^^ phase) ∧ y n=(x n ^^ (x j ^^ sign)) := by
  let mask := a j ^^ atGate a 0 i j
  let g := fun v => Chain.changed (bank (put a j v) R) i 0
  have f (v : Bool) : g v=(v ^^ g false) := by
    have b : g false≠g true := p.distinguishes
    cases v
    · simp
    exact (show ∀x y : Bool,x≠y → y=(true ^^ x) by decide) _ _ b
  refine ⟨mask,mask ^^ g false,fun v tail => ?_⟩
  let w := literal a j (R (i+1)) v tail
  have e : Same j w a := literal_prefix _ _ _ p.hi
  have l : Same (R i) w a := fun k y => e k (Nat.lt_of_lt_of_le y p.lo)
  have low := h.order (Nat.zero_le i)
  rw [h.low] at low
  have b := literal_value a tail v p.hi
  have x : atGate w 0 i j=(v ^^ mask) := by
    have r := generated e (time (stage (0+Chain.delay i)))
    rw [show w j=v from b] at r
    exact r
  refine ⟨(read_same (fun k y => l _ (by omega))).trans p.init,b,cut_tail _ _ _,?_,x,?_⟩
  · exact fun k t => (h.change_same t l 0).trans (p.past k t)
  have y : (atGate w 0 i (R (i+1)) ^^ atGate w 0 (i+1) (R (i+1)))=(v ^^ g false) :=
    (h.change_same (Nat.lt_succ_self i) (cut_prefix (put a j v) (R (i+1)) tail) 0).trans (f v)
  exact (show ∀c d z v m b : Bool,(c ^^ d)=(v ^^ b) → z=(v ^^ m) →
    d=(c ^^ (z ^^ (m ^^ b))) by decide) _ _ _ _ _ _ y x

/-- The old target value at the actual gate time is a free operand.
    Set just its initial cell to compensate for the preceding motion.
    No higher cells enter the choice. -/
theorem preload (a : Tape) (i n : Nat) (old : Bool) :
    ∃bit,∀tail,
      let w := put (cut a n tail) n bit
      Same n w a ∧ atGate w 0 i n=old ∧ (∀j,w (n+1+j)=tail (1+j)) := by
  let mask := a n ^^ atGate a 0 i n
  refine ⟨old ^^ mask,fun tail => ?_⟩
  let w := put (cut a n tail) n (old ^^ mask)
  have e : Same n w a := by
    intro k l
    simp [w,put,cut,l,Nat.ne_of_lt l]
  refine ⟨e,?_,fun j => ?_⟩
  · have t := generated e (time (stage (0+Chain.delay i)))
    have v : w n=(old ^^ mask) := by simp [w,put]
    rw [v] at t
    exact t.trans ((show ∀x y : Bool,(x ^^ y ^^ y)=x by decide) old mask)
  rw [put,if_neg (by omega : n+1+j≠n),Nat.add_assoc,cut_tail]

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
