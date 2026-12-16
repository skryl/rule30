import Rule30.PentaTollEastStrikeGridFifoSerialRecover

/-! One conditional push microstep per letter of each appendant,
then one unconditional pop. This expansion has the same tape after
a full revolution as the existing cyclic tag program. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 740

def rule (r : Word) := r.map some ++ [none]
def block (p : CTS.Program) : Nat → Nat → List Op
  | _,0 => []
  | i,n+1 => rule (p.rules ⟨i%p.size,Nat.mod_lt _ p.positive⟩) ++ block p (i+1) n

def period (p : CTS.Program) := p.size + ((List.ofFn p.rules).map List.length).sum

theorem idle (ops : List Op) : fire ops []=[] := by
  induction ops with
  | nil => rfl
  | cons op ops ih => rw [fire];cases op <;> exact ih

theorem appends (r : Word) (b : Bool) (w : Word) :
    fire (r.map some) (b::w)=(b::w)++if b then r else [] := by
  induction r generalizing w with
  | nil => cases b <;> simp [fire]
  | cons c r ih =>
    rw [List.map_cons,fire]
    change fire _ (b::(w++push b c))=_
    rw [ih]
    cases b <;> simp [push,List.append_assoc]

theorem single (r w : Word) :
    fire (rule r) w=(Tag.pop r).step w := by
  cases w with
  | nil => rw [idle];rfl
  | cons b w =>
    rw [rule,join,appends,Tag.first]
    rfl

theorem collapse (p : CTS.Program) (i n : Nat) (w : Word) :
    fire (block p i n) w=(Tag.table p i n).step w := by
  induction n generalizing i w with
  | zero => rw [block,fire,Tag.table,Machine.same]
  | succ n ih =>
    rw [block,join,single,ih,Tag.table,Machine.composed]

theorem blockSize (p : CTS.Program) (i n : Nat) (l : i+n=p.size) :
    (block p i n).length=n+(((List.ofFn p.rules).drop i).map List.length).sum := by
  induction n generalizing i with
  | zero =>
    rw [block,List.drop_eq_nil_of_le (by rw [List.length_ofFn];omega)]
    rfl
  | succ n ih =>
    have a : i<(List.ofFn p.rules).length := by rw [List.length_ofFn];omega
    have b : i<p.size := by omega
    have z : (⟨i%p.size,Nat.mod_lt _ p.positive⟩ : Fin p.size)=⟨i,b⟩ :=
      Fin.ext (Nat.mod_eq_of_lt b)
    rw [block,List.length_append,rule,List.length_append,List.length_map,ih (i+1) (by omega),
      List.drop_eq_getElem_cons a,List.map_cons,List.sum_cons,List.getElem_ofFn,z,
      List.length_cons,List.length_nil]
    omega

theorem total (p : CTS.Program) : (block p 0 p.size).length=period p := by
  rw [blockSize _ _ _ (Nat.zero_add _),List.drop_zero,period]

def compile (p : CTS.Program) (d : Nat) (l : period p≤2^d) : Table where
  d := d
  ops := block p 0 p.size
  positive := by rw [total,period];exact Nat.lt_of_lt_of_le p.positive (Nat.le_add_right _ _)
  fits := by rw [total];exact l

variable {p : CTS.Program} {d : Nat} (l : period p≤2^d)

theorem exact (w : Word) (k : Nat) :
    ∃h,iterateSource (compile p d l).machine.step ((compile p d l).encode w) (period p*k)=
      text d 0 (iterateSource CTS.next (CTS.initial p w) (p.size*k)).tape h := by
  induction k with
  | zero => exact ⟨[true],rfl⟩
  | succ k ih =>
    obtain ⟨h,r⟩ := ih
    rw [Nat.mul_succ,Tag.add,r,Nat.mul_succ,Tag.add]
    obtain ⟨g,a⟩ := (compile p d l).turn
      (iterateSource CTS.next (CTS.initial p w) (p.size*k)).tape h
    change iterateSource _ _ (block p 0 p.size).length=text d _ (fire (block p 0 p.size) _) _ at a
    rw [total,collapse] at a
    obtain ⟨v,b,_⟩ := Tag.running p w k
    refine ⟨g,a.trans ?_⟩
    rw [b.1,b.turn.1]

theorem correct (w : Word) :
    Halts (compile p d l).machine.step halted ((compile p d l).encode w) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨k,u⟩
    have a : 0<period p := by rw [period];exact Nat.lt_of_lt_of_le p.positive (Nat.le_add_right _ _)
    have z := (compile p d l).persist ((compile p d l).run w k).1 u (period p*k-k)
    obtain ⟨h,r⟩ := exact l w k
    rw [←Tag.add,Nat.add_sub_of_le (Nat.le_mul_of_pos_left k a),r,empty] at z
    exact ⟨p.size*k,z⟩
  rintro ⟨k,u⟩
  obtain ⟨h,r⟩ := exact l w k
  refine ⟨period p*k,?_⟩
  rw [r,empty]
  have z := Tag.enough u (p.size*k-k)
  rw [←Tag.add,Nat.add_sub_of_le (Nat.le_mul_of_pos_left k p.positive)] at z
  exact z

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
