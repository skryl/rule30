import Rule30.HiddenFollowRotorPulse

/-!
One infinite board, with the same 40,596-cell periodic tails for all
eight settings. Loading a new value changes only three raw cells.
On the reference setting the entire board returns every 34 ticks in
the moving frame, including the field that receives outgoing pulses.
-/
namespace Rule30.HiddenFollow.Phase.Rotor
open HiddenTile
open Ruler (frame)

def Board (x : Row) (j : Int) (m : Mem) :=
  Strip x j 837 m.deck ∧ East x j 11 ∧ Tap.Supply x j 37

def load (m : Mem) : Row := fun i =>
  if i<0 then Tap.background 37 (-1-i).toNat
  else if i<837 then m.deck.testBit i.toNat
  else (body true (11+21*((i-837).toNat/1194))).testBit ((i-837).toNat%1194)

def write (x : Row) (j : Int) (m : Mem) : Row := fun i =>
  if i=j+345 then m.a else if i=j+347 then m.b else if i=j+348 then m.sel else x i

variable {x : Row} {j : Int} {m : Mem}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1400

theorem prepared (m : Mem) : Board (load m) 0 m := by
  refine ⟨?_,?_,Tap.supply ?_⟩
  · intro i l
    rw [load,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  · intro q i l
    rw [load,if_neg (by omega),if_neg (by omega),
      show ((0:Int)+837+1194*↑q+↑i-837).toNat/1194=q by omega,
      show ((0:Int)+837+1194*↑q+↑i-837).toNat%1194=i by omega]
  intro i l
  rw [load,if_pos l,Int.zero_sub]

theorem west (m : Mem) (i : Int) (l : i<0) : load m (i-40596)=load m i := by
  rw [load,load,if_pos (by omega),if_pos l,
    show (-1-(i-40596)).toNat=(-1-i).toNat+40596 by omega,Tap.periodic]

theorem east (m : Mem) (i : Int) (l : 837≤i) : load m (i+40596)=load m i := by
  rw [load,load,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    body,body,show (i+40596-837).toNat%1194=(i-837).toNat%1194 by omega,
    show (11+21*((i+40596-837).toNat/1194))%34=(11+21*((i-837).toNat/1194))%34 by omega]

theorem Board.stream (h : Board x j m) (n : Nat) : Cycle (frame x (34*n)) j m :=
  running (reading h.1) h.2.1 n

theorem Board.clock (h : Board x j rest) (t : Nat) :
    Cold (frame x t) (j+837) (24+t) [false] ∧ Tap.Supply (frame x t) j (37+t) := by
  have c : Cold x (j+837) 24 [false] := by
    rw [Cold,show j+837-↑(span false)=j by rw [show span false=837 by rfl];omega,←silent]
    exact ⟨h.1,trivial⟩
  have k (t : Nat) : Cold (frame x t) (j+837) (24+t) [false] := by
    apply c.wait
    intro i _
    have e := h.2.1.active i 0
    rw [Int.natCast_zero,Int.mul_zero,Int.add_zero] at e
    exact (exposed (b:=true) e).rephase (by omega)
  refine ⟨k t,h.2.2.wait ?_ rfl⟩
  intro i _
  have u := k i
  rw [Cold,show j+837-↑(span false)=j by rw [show span false=837 by rfl];omega] at u
  exact (exposed u.1).rephase (by omega)

theorem Board.returning (h : Board x j rest) (n : Nat) : Board (frame x (34*n)) j rest := by
  obtain ⟨c,w⟩ := h.clock (34*n)
  refine ⟨?_,h.2.1.returning n,fun k => (w k).rephase (by omega)⟩
  have v := c.rephase (q:=24) (by omega)
  rw [Cold,show j+837-↑(span false)=j by rw [show span false=837 by rfl];omega] at v
  rw [silent]
  exact v.1

set_option maxHeartbeats 5000000 in
theorem cell (m u : Mem) (i : Nat) :
    m.deck.testBit i=if i=345 then m.a else if i=347 then m.b else if i=348 then m.sel
      else u.deck.testBit i := by
  by_cases e : i<349
  · have p (m : Mem) (k : Nat) (l : k<4) : m.deck.testBit (345+k)=m.word.testBit k := by
      have f : ∀n : Fin 4,m.deck.testBit (345+n.val)=m.word.testBit n.val := by
        rcases m with ⟨_|_,_|_,_|_⟩ <;> decide +kernel
      exact f ⟨k,l⟩
    by_cases g : i<345
    · rw [Mem.deck,Mem.deck,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),
        Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),if_pos g,if_pos g,
        if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    have q : ∀n : Fin 4,m.word.testBit n.val=if n.val=0 then m.a else if n.val=2 then m.b
        else if n.val=3 then m.sel else u.word.testBit n.val := by
      rcases m with ⟨_|_,_|_,_|_⟩ <;> rcases u with ⟨_|_,_|_,_|_⟩ <;> decide
    obtain ⟨k,v,w⟩ : ∃k : Nat,k<4 ∧ i=345+k := ⟨i-345,by omega,by omega⟩
    subst i
    simp only [p m k v,p u k v,show (345+k=345)=(k=0) by apply propext;omega,
      show (345+k=347)=(k=2) by apply propext;omega,
      show (345+k=348)=(k=3) by apply propext;omega]
    exact q ⟨k,v⟩
  have g (m : Mem) : m.word<2^4 := by rcases m with ⟨_|_,_|_,_|_⟩ <;> decide
  rw [Mem.deck,Mem.deck,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Mem.core,Mem.core,Nat.testBit_two_pow_mul_add _ (g m),Nat.testBit_two_pow_mul_add _ (g u),
    if_neg (by omega),if_neg (by omega)]

theorem Board.write {u : Mem} (h : Board x j u) (m : Mem) : Board (Rotor.write x j m) j m := by
  refine ⟨?_,?_,fun n => (h.2.2 n).congr ?_⟩
  · intro i l
    simp only [Rotor.write,cell m u,h.1 i l,
      show (j+↑i=j+345)=(i=345) by apply propext;omega,
      show (j+↑i=j+347)=(i=347) by apply propext;omega,
      show (j+↑i=j+348)=(i=348) by apply propext;omega]
  · intro q i l
    rw [Rotor.write,if_neg (by omega),if_neg (by omega),if_neg (by omega),h.2.1 q i l]
  intro i l
  rw [Rotor.write,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem same_tape (m u : Mem) : load m=write (load u) 0 m := by
  funext i
  rw [write,load,load]
  by_cases l : i<0
  · rw [if_pos l,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos l]
  rw [if_neg l,if_neg l]
  by_cases g : i<837
  · simp only [if_pos g,if_pos g,cell m u,
      show (i=(0:Int)+345)=(i.toNat=345) by apply propext;omega,
      show (i=(0:Int)+347)=(i.toNat=347) by apply propext;omega,
      show (i=(0:Int)+348)=(i.toNat=348) by apply propext;omega]
  rw [if_neg g,if_neg g,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

end Rule30.HiddenFollow.Phase.Rotor
