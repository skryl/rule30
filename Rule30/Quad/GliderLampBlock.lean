import Rule30.Quad.GliderLampTail

/-! A promise family of two unary numbers, padded to equal slot counts.
The only comparison is in the orbit. The two fields occupy disjoint
input intervals and the receiver is a function of the slot count. -/
namespace Rule30.Quad.Glider.Lamp.Block
open Branch (Block score)
open List (replicate)

def total (w : Block) := Tally.count (Tally.program w) w.length

theorem prefixOp (w v : Block) (i : Nat) (h : i<w.length) :
    Tally.program (w++v) i=Tally.program w i := by
  rw [Tally.program,Tally.program,dif_pos (by rw [List.length_append];omega),
    dif_pos h,List.getElem_append_left h]

theorem suffixOp (w v : Block) (i : Nat) (h : w.length≤i) :
    Tally.program (w++v) i=
      if g:i-w.length<v.length then v[i-w.length] else Tally.fill i := by
  rw [Tally.program]
  by_cases a : i-w.length<v.length
  · rw [dif_pos (by rw [List.length_append];omega),dif_pos a,List.getElem_append_right h]
  rw [dif_neg (by rw [List.length_append];omega),dif_neg a]

theorem prefixSum (w v : Block) (i : Nat) (h : i≤w.length) :
    Tally.count (Tally.program (w++v)) i=Tally.count (Tally.program w) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Tally.count,Tally.count,ih (by omega),prefixOp _ _ _ (by omega)]

theorem plus (w v : Block) : total (w++v)=total w+total v := by
  have g (i : Nat) (e : i≤v.length) :
      Tally.count (Tally.program (w++v)) (w.length+i)=
      total w+Tally.count (Tally.program v) i := by
    induction i with
    | zero => simp [prefixSum w v _ (Nat.le_refl _),Tally.count,total]
    | succ i ih =>
      rw [Nat.add_succ,Tally.count,ih (by omega),suffixOp _ _ _ (by omega),
        dif_pos (by omega),Tally.count,Tally.program,dif_pos (by omega),
        Int.add_assoc]
      simp [show w.length+i-w.length=i by omega]
  unfold total
  rw [List.length_append]
  exact g _ (Nat.le_refl _)

theorem many (n : Nat) (o : Tally.Op) : total (replicate n o)=↑n*o.change := by
  induction n with
  | zero => simp [total,Tally.count]
  | succ n ih =>
    rw [List.replicate_succ,←List.singleton_append,plus,ih,
      show total [o]=o.change by simp [total,Tally.count,Tally.program],
      Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

def high (n a : Nat) : Block := replicate a .inc ++ replicate (n-a) (.test false false)
def low (n b : Nat) : Block := replicate b .dec ++ replicate (n-b) (.test false false)
def word (n a b : Nat) := high n a ++ low n b
def program (w : Block) : Branch.Program := [.compare w]
def input (w : Block) := seed (program w) false

theorem lengths (n a b : Nat) (u : a≤n) (v : b≤n) :
    (high n a).length=n ∧ (low n b).length=n ∧ (word n a b).length=2*n := by
  simp [word,high,low];omega

theorem amount (n a b : Nat) : score (word n a b) false=↑a-↑b := by
  change (0 : Int)+total (word n a b)=_
  rw [word,high,low,plus,plus,plus,many,many,many,many]
  simp [Tally.Op.change];omega

theorem result (w : Block) (v : 0≤score w false) :
    FastReturn.alarm.eventually (input w) ↔ score w false=0 := by
  have a : Branch.valid false (program w) := ⟨v,True.intro⟩
  rw [input,detects a,program,Branch.output,Branch.output,Branch.Op.output,beq_iff_eq]

theorem equal (n a b : Nat) (v : b≤a) :
    FastReturn.alarm.eventually (input (word n a b)) ↔ a=b := by
  rw [result _ (by rw [amount];omega),amount]
  omega

end Rule30.Quad.Glider.Lamp.Block
