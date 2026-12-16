import Rule30.HiddenTileHollySixteenTenTagQuadDecision

/-! Repeating any number of holds, one increment and one
decrement supplies a single physical clock on three starting
values. The fourth value causes the first missing high. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream.Counter
open Count (found anchor)

def delay (n : Nat) : Feed := fun k =>
  if k%(n+2)=n then 2 else if k%(n+2)=n+1 then 0 else 1
def ticks (n : Nat) := period*(5*(n+2))
def start (e : Encoding) (v : Value) := e.row (tape (code v))
def common (n : Nat) (e : Encoding) :=
  ∀v : Value,Present (start e v) (supply (delay n) 0) (record (code v))

theorem delay.periodic (n k : Nat) : delay n (k+(n+2))=delay n k := by
  rw [delay,delay,Nat.add_mod_right]

theorem existsClock (n : Nat) : ∃e : Encoding,common n e := by
  obtain ⟨a,p,l,_,g⟩ := recurring (delay.periodic n) (by omega)
  exact ⟨install (supply (delay n) 0) (key ∘ label) a p l,fun v => g (code v)⟩

theorem cycle (n k : Nat) (v : Value) :
    value (delay n) v k=if k%(n+2)=n+1 then change v 2 else v := by
  have hold : ∀v : Value,change v 1=v := by decide
  have back : ∀v : Value,change (change v 2) 0=v := by decide
  induction k with
  | zero => rw [value,Nat.zero_mod,if_neg (by omega)]
  | succ k ih =>
    rw [value,ih,delay,←Nat.mod_add_mod]
    have l := Nat.mod_lt k (show 0<n+2 by omega)
    by_cases a : k%(n+2)=n
    · simp only [a,if_true,Nat.mod_eq_of_lt (show n+1<n+2 by omega),if_neg (show n≠n+1 by omega)]
    by_cases b : k%(n+2)=n+1
    · rw [if_neg a,if_pos b,if_pos b,back,b,show n+1+1=n+2 by omega,Nat.mod_self,if_neg (by omega)]
    rw [if_neg a,if_neg b,if_neg b,hold,Nat.mod_eq_of_lt (show k%(n+2)+1<n+2 by omega),if_neg (by omega)]

theorem lower (n : Nat) (v : Value) (a : v≠3) (k : Nat) : valid (delay n) v k := by
  intro u _
  rw [cycle,delay]
  by_cases p : u%(n+2)=n
  · rw [if_neg (by omega),if_pos p]
    exact (by decide : ∀v : Value,v≠3 → 1≤v.val+(2:Op).val ∧ v.val+(2:Op).val≤4) v a
  rw [if_neg p]
  split
  · exact (by decide : ∀v : Value,v≠3 →
      1≤(change v 2).val+(0:Op).val ∧ (change v 2).val+(0:Op).val≤4) v a
  exact (by decide : ∀v : Value,1≤v.val+(1:Op).val ∧ v.val+(1:Op).val≤4) v

theorem upper (n : Nat) : fails (delay n) 3 n := by
  constructor
  · intro k l
    rw [cycle,delay,Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    unfold legal;decide
  rw [cycle,delay,Nat.mod_eq_of_lt (by omega),if_neg (show n≠n+1 by omega),if_pos rfl]
  unfold legal;decide

theorem due (n : Nat) : deadline (delay n) n=5*(n+2) := by
  rw [deadline,delay,Nat.mod_eq_of_lt (by omega),if_pos rfl,if_neg (by decide)]

variable {e : Encoding} {n : Nat} {v w : Value}

theorem common.noAlarm (g : common n e) (a : v≠3) : ¬∃t,found (start e v) t := by
  rw [appears (g v)]
  rintro ⟨k,b⟩
  exact healthy (lower n v a) k b

theorem common.alarm (g : common n e) (t : Nat) :
    found (start e 3) t ↔ ∃k,t=anchor k ∧ 5*(n+2)≤k := by
  rw [detector (g 3) (upper n),due]

theorem common.same (g : common n e) (a : v≠3) (b : w≠3) (t : Nat) :
    run (start e v) t sensor=run (start e w) t sensor := by
  apply Decidable.byContradiction
  intro d
  obtain ⟨k,_,z⟩ := (trace (g v) (g w) t).mp d
  exact healthy (lower n v a) _ (z.mpr (healthy (lower n w b) k))

theorem common.difference (g : common n e) (a : v≠3) (t : Nat) :
    run (start e 3) t sensor≠run (start e v) t sensor ↔
      ∃k,t=monitor k ∧ 5*(n+2)≤k := by
  simp only [trace (g 3) (g v),untilFailure (upper n),due,ne_eq,
    healthy (lower n v a),not_false_eq_true,iff_true]

theorem common.running (g : common n e) (a : v≠3) (t : Nat) :
    run (start e v) (ticks n+t) sensor=run (start e v) t sensor := by
  have z := Stream.running (g v) (5*(n+2))
  have c : supply (delay n) (5*(n+2))=supply (delay n) 0 := by
    simpa using supplyCycle (delay.periodic n) 0
  have u : position (delay n) (code v) (5*(n+2))=record (code v) := by
    rw [position,show 5*(n+2)/5=n+2 by omega,show 5*(n+2)%5=0 by omega,stage,
      realized (lower n v a _),cycle,Nat.mod_self,if_neg (by omega)]
  rw [u,c] at z
  rw [ticks,run_add]
  apply Decidable.byContradiction
  intro d
  obtain ⟨k,_,b⟩ := (trace z (g v) t).mp d
  exact healthy (lower n v a) _ (b.mpr (healthy (lower n v a) k))

theorem common.first (g : common n e) (a : v≠3) :
    run (start e 3) (66315*n+133973) sensor=false ∧
    run (start e v) (66315*n+133973) sensor=true ∧
    ∀t,t<66315*n+133973 → run (start e 3) t sensor=run (start e v) t sensor := by
  have h := (Stream.alarm (g 3) (5*(n+2))).mpr
    ((untilFailure (upper n) _).mpr (Nat.le_of_eq (due n)))
  have l := (g.difference a _).mpr ⟨5*(n+2),rfl,Nat.le_refl _⟩
  rw [show 66315*n+133973=monitor (5*(n+2)) by unfold monitor;omega]
  refine ⟨h,?_,?_⟩
  · rw [h] at l
    exact (by decide : ∀w : Bool,false≠w → w=true) _ l
  intro t u
  apply Decidable.byContradiction
  intro d
  obtain ⟨k,rfl,z⟩ := (g.difference a t).mp d
  unfold monitor at u
  omega

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream.Counter
