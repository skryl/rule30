import Rule30.TwoSixChainBus

/-!
Complete change of control and operands by one raw answer. Fix the
seed and replace that single cell at tick one in an alternate run.
The entire emitted record, including the halt bit, follows the new
answer. The ordinary run needs no edit. Repetition uses reloading.
-/
namespace Rule30.Two.Six.Chain
open Cell (Job)
open Ray (Label Table)

variable {m : Nat} {z : Job m} {s : Bool} {a : Tape}

def digitAt (a : Tape) (m i : Nat) :=
  let k := m+3+3*i
  unpack (a 0) ((a (k+0)).toNat+2*(a (k+1)).toNat+4*(a (k+2)).toNat)

def decode (a : Tape) (m n : Nat) : Finite.Record (Label m) :=
  (Ray.ROM.takeLabel (fun i => a (i+2)) m,
    List.ofFn fun i : Fin (n+1) => digitAt a m i.val)

theorem Shows.format (h : Shows z a s) : a 0=reversed z.mode := by
  rw [h 0 (by unfold size;omega)]
  cases s <;> rfl

theorem Shows.head (h : Shows z a s) (i : Nat) (l : i<m+2) : a (i+1)=z.top i s := by
  rw [h _ (by unfold size Cell.Job.count;omega),bus,if_neg (by omega),
    if_pos (by omega),Nat.add_sub_cancel]
  cases s <;> rfl

theorem Shows.halt (h : Shows z a s) : a 1=z.alarm s := h.head 0 (by omega)

theorem Shows.pc (h : Shows z a s) (i : Nat) (l : i≤m) : a (i+2)=decide (i=(z.label s).val) := by
  rw [h.head (i+1) (by omega),Cell.Job.top,if_neg (by omega),Nat.add_sub_cancel]

theorem Shows.bit (h : Shows z a s) (v : Allowed z.xs) (i : Nat) (l : i≤z.xs.length)
    (u : Fin 3) :
    a (m+3+3*i+u.val)=
      (pack (reversed z.mode) (update (Cell.active z.mode s) (data z.xs) i)).testBit u.val := by
  have b : prev (data z.xs) i<6 := by cases i with
    | zero => exact (by decide : 0<6)
    | succ k => exact v k
  rw [h _ (by unfold size Cell.Job.count;omega),bus,if_neg (by omega),if_neg (by omega)]
  dsimp only
  have e : (⟨(m+3+3*i+u.val-(m+3))%3, by omega⟩ : Fin 3)=u := Fin.ext (by simp only;omega)
  rw [e,show (m+3+3*i+u.val-(m+3))/3=i by omega,digitPair,chosen _ _ _ _ _ _ b (v _) (v _)]
  rfl

theorem Shows.digit (h : Shows z a s) (v : Allowed z.xs) (i : Nat) (l : i≤z.xs.length) :
    digitAt a m i=data (sweep (Cell.active z.mode s) 0 z.xs) i := by
  have e := safe (Cell.active z.mode s) v i
  rw [Six.output] at e
  have p (d : Nat) (b : d<6) :
      (d.testBit 0).toNat+2*(d.testBit 1).toNat+4*(d.testBit 2).toNat=d := by
    exact (show ∀ d : Fin 6,
      (d.val.testBit 0).toNat+2*(d.val.testBit 1).toNat+4*(d.val.testBit 2).toNat=d.val
      by decide +kernel) ⟨d,b⟩
  rw [Six.output,digitAt,h.format,h.bit v i l ⟨0,by decide⟩,h.bit v i l ⟨1,by decide⟩,
    h.bit v i l ⟨2,by decide⟩,p _ (small _ e),inverse _ e]

theorem Shows.result (h : Shows z a s) (v : Allowed z.xs) :
    decode a m z.xs.length=(z.label s,sweep (Cell.active z.mode s) 0 z.xs) := by
  refine Prod.ext (Ray.ROM.take_eq _ (fun i l => h.pc i (by omega))) ?_
  simp only [decode]
  apply List.ext_getElem
  · simp [length]
  intro i l b
  simp only [List.getElem_ofFn]
  rw [h.digit v i (by rw [length] at b;omega)]
  simp [data,b]

theorem instruction (z : Job m) (j : Int) (v : Allowed z.xs) :
    decode (scan (start z j) j) m z.xs.length=Finite.step z.p (z.q,z.xs) ∧
    (run (start z j) 17 (j-11)=true ↔ Finite.stopped z.p (Finite.step z.p (z.q,z.xs))) := by
  have h := ordinary z j
  constructor
  · rw [h.result v,← z.selected_record v,z.physical.record v z.ordinary]
  have t := timing (start z j) j 1
  rw [show j+5-8*(↑(1:Nat)+1)=j-11 by omega] at t
  rw [← t,h.halt,← z.physical.halt]
  exact z.stop v

theorem change (z : Job m) (j : Int) (v : Allowed z.xs) (b : Bool) :
    let t := read (edit z j b) (j+1)
    decode t m z.xs.length=(z.label b,sweep (Cell.active z.mode b) 0 z.xs) ∧ t 1=z.alarm b :=
  ⟨(forced z j b).result v,(forced z j b).halt⟩

def cycle (p : Table m) (q : Finite.Record (Label m)) :=
  decode (scan (start ⟨p,q.1,q.2⟩ 11) 11) m q.2.length

theorem rounds (p : Table m) (q : Finite.Record (Label m)) (h : Allowed q.2) (k : Nat) :
    iterateSource (cycle p) q k=iterateSource (Finite.step p) q k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    have e : cycle p q=Finite.step p q := (instruction ⟨p,q.1,q.2⟩ 11 h).1
    rw [iterateSource,iterateSource,e,ih]
    exact safe _ h

theorem equivalent (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
    Halts (cycle p) (Finite.stopped p) (Finite.initial c) := by
  rw [Finite.equivalent]
  apply exists_congr
  intro k
  rw [rounds p _ (digits (initial c.x c.y))]

end Rule30.Two.Six.Chain
