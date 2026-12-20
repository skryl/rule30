import Rule30.Packet

/-! On a period-five background change one X letter from 1 to 0.
Both one-hot choices start in the same surroundings. Rows 102 and
240 give three changes apiece. Resetting the three Y signals in
either host yields the same four selected X positions at row 240. -/
namespace Rule30.TrackSpool.Pulse
open Packet
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
set_option exponentiation.threshold 800

def base (z i : Int) := decide ((z-i)%5<3)
def input (z : Int) (b : Bool) (i : Int) :=
  if i=z-2 then b else if i=z+2 then !b else base z i
def ySites (x : Row) (z : Int) := (x (z-17),x (z-26),x (z-42))
def xSites (x : Row) (z : Int) := (x (z+2),x (z-2),x (z-5),x (z-27))
def set (x : Row) (z : Int) (a b c : Bool) (i : Int) :=
  if i=z-17 then a else if i=z-26 then b else if i=z-42 then c else x i
def replay (z : Int) (v a b c : Bool) :=
  run (set (run (input z v) 102) (z+102) a b c) 138

def core := (2^525-1)/31*7
def seed (v : Bool) := core ^^^ (if v then 0 else 2^40 ||| 2^44)
def shown (v : Bool) := evolve (seed v) 102
def corrections (v a b c : Bool) :=
  (if a=v then 0 else 2^25) ||| (if b=v then 0 else 2^16) ||| (if c=v then 0 else 1)
def changed (v a b c : Bool) := shown v ^^^ corrections v a b c
def arrived (v a b c : Bool) := evolve (changed v a b c) 138

theorem shownBits (v : Bool) :
    ((shown v).testBit 25,(shown v).testBit 16,(shown v).testBit 0)=(v,v,v) := by
  decide +revert +kernel

theorem lastBits (v a b c : Bool) :
    ((arrived v a b c).testBit 29,(arrived v a b c).testBit 25,
      (arrived v a b c).testBit 22,(arrived v a b c).testBit 0)=(false,a,a,a ^^ b ^^ c) := by
  decide +revert +kernel

theorem periodic (i : Nat) (l : i<525) :
    core.testBit i=decide (((42:Int)-i)%5<3) := by
  have low : ∀ k : Fin 5,core.testBit k.val=decide (((42:Int)-k.val)%5<3) := by decide +kernel
  have rep : core >>> 5=core % 2^520 := by decide +kernel
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<5
    · exact low ⟨i,h⟩
    have a := congrArg (fun n => Nat.testBit n (i-5)) rep
    dsimp only at a
    rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
      show 5+(i-5)=i by omega,ih (i-5) (by omega) (by omega)] at a
    rw [a,show ((42:Int)-↑(i-5:Nat))%5=(42-↑i)%5 by omega]

theorem initial (z : Int) (v : Bool) : Has (input z v) (z-42) 525 (seed v) := by
  intro i l
  rw [seed,Nat.testBit_xor,periodic _ l,input,base,
    show z-(z-42+↑i)=42-↑i by omega]
  by_cases a : i=40
  · subst i;rw [if_pos (show z-42+↑(40:Nat)=z-2 by omega)];cases v <;> decide +kernel
  by_cases b : i=44
  · subst i;rw [if_neg (show z-42+↑(44:Nat)≠z-2 by omega),if_pos (show z-42+↑(44:Nat)=z+2 by omega)];cases v <;> decide +kernel
  rw [if_neg (show z-42+↑i≠z-2 by omega),if_neg (show z-42+↑i≠z+2 by omega)]
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.testBit_or,Nat.testBit_two_pow,decide_eq_false (Ne.symm a),decide_eq_false (Ne.symm b),Nat.zero_testBit,Bool.false_or,Bool.xor_false]

theorem stored (z : Int) (v : Bool) :
    Has (run (input z v) 102) (z+102-42) 321 (shown v) := by
  rw [show z+102-42=z-42+↑(102:Nat) by omega]
  exact (initial z v).after 102 (by decide)

theorem generation (z : Int) (v : Bool) :
    ySites (run (input z v) 102) (z+102)=(v,v,v) := by
  have h := stored z v
  rw [ySites,←shownBits v,show z+102-17=z+102-42+↑(25:Nat) by omega,
    show z+102-26=z+102-42+↑(16:Nat) by omega,←h _ (by decide),←h _ (by decide)]
  exact congrArg (fun p => ((shown v).testBit 25,(shown v).testBit 16,p))
    (by simpa using (h 0 (by decide)).symm)

theorem write {x : Row} {z : Int} {v : Bool}
    (g : Has x (z-42) 321 (shown v)) (a b c : Bool) :
    Has (set x z a b c) (z-42) 321 (changed v a b c) := by
  intro i l
  rw [set,←g _ l]
  have q := shownBits v
  simp only [Prod.mk.injEq] at q
  by_cases u : i=25
  · subst i;rw [if_pos (by omega),changed,Nat.testBit_xor,q.1]
    cases v <;> cases a <;> cases b <;> cases c <;> decide
  by_cases r : i=16
  · subst i;rw [if_neg (by omega),if_pos (by omega),changed,Nat.testBit_xor,q.2.1]
    cases v <;> cases a <;> cases b <;> cases c <;> decide
  by_cases s : i=0
  · subst i;rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),changed,Nat.testBit_xor,q.2.2]
    cases v <;> cases a <;> cases b <;> cases c <;> decide
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [changed,Nat.testBit_xor,corrections,Nat.testBit_or,Nat.testBit_or]
  split <;> split <;> split <;> simp only [show (1:Nat)=2^0 by decide,Nat.testBit_two_pow,decide_eq_false (Ne.symm u),decide_eq_false (Ne.symm r),decide_eq_false (Ne.symm s),Nat.zero_testBit,Bool.false_or,Bool.xor_false]

theorem feedback (z : Int) (v a b c : Bool) :
    xSites (replay z v a b c) (z+225)=(false,a,a,a ^^ b ^^ c) := by
  have h : Has (replay z v a b c) (z+198) 45 (arrived v a b c) := by
    rw [show z+198=z+102-42+↑(138:Nat) by omega]
    exact (write (stored z v) a b c).after 138 (by decide)
  rw [xSites,←lastBits v a b c,h 29 (by decide),h 25 (by decide),h 22 (by decide),h 0 (by decide)]
  rw [show z+198+↑(29:Nat)=z+225+2 by omega,show z+198+↑(25:Nat)=z+225-2 by omega,
    show z+198+↑(22:Nat)=z+225-5 by omega,show z+198+↑(0:Nat)=z+225-27 by omega]

theorem plain (z : Int) (v : Bool) :
    replay z v v v v=run (input z v) 240 := by
  have e := generation z v
  simp only [ySites,Prod.mk.injEq] at e
  have p : set (run (input z v) 102) (z+102) v v v=run (input z v) 102 := by
    funext i
    rw [set]
    split
    · rename_i h;rw [h,e.1]
    split
    · rename_i h;rw [h,e.2.1]
    split
    · rename_i h;rw [h,e.2.2]
    rfl
  rw [replay,p,←run_add]

theorem received (z : Int) (v : Bool) :
    xSites (run (input z v) 240) (z+225)=(false,v,v,v) := by
  rw [←plain,feedback];cases v <;> rfl

end Rule30.TrackSpool.Pulse
