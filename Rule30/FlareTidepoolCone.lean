import Rule30.FlareTidepoolRead

/-! The entire eastern half-line uses Rule 30 with an explicit
periodic left neighbor. Packed execution on an exact finite cone
is enough to check a chosen observation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a i : Int} {b : Bool} {t u n m k : Nat}

def drive (t : Nat) := (low (t%11)).testBit 5

theorem neighborhood (h : Pool x) (t : Nat) : run x t 5=drive t := by
  have e := congrArg (fun v : Nat => v.testBit 5) (prefixWord h t).1
  change (_%2^6).testBit 5=drive t at e
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by decide : 5<6),Bool.true_and,
    word_bit _ _ (show 5<11 by decide)] at e
  exact e

def update (t v : Nat) := ((v <<< 1) ||| (drive t).toNat) ^^^ (v ||| (v >>> 1))

def packed (v : Nat) : Nat → Nat
  | 0 => v
  | t+1 => update t (packed v t)

def Starts (x : Row) (m v : Nat) :=
  ∀i : Nat, i<m → x (6+↑i)=v.testBit i

theorem cone {v i : Nat} (h : Pool x) (z : Starts x m v) (g : i+t<m) :
    run x t (6+↑i)=(packed v t).testBit i := by
  induction t generalizing i with
  | zero => exact z _ (by omega)
  | succ t ih =>
    rw [run,Rule30.step,localRule,packed,update,Nat.testBit_xor,Nat.testBit_or,
        Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_shiftRight,
        ih (i:=i) (by omega),show 6+↑i+1=(6:Int)+↑(1+i:Nat) by omega,ih (i:=1+i) (by omega)]
    cases i with
    | zero =>
      rw [show (6:Int)+↑(0:Nat)-1=5 by decide,neighborhood h]
      cases drive t <;> rfl
    | succ i =>
      rw [show (6:Int)+↑(i+1:Nat)-1=6+↑i by omega,ih (i:=i) (by omega)]
      have z : (drive t).toNat<2^(i+1) := by
        have : 2^1≤2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
        cases drive t <;> simp <;> omega
      rw [Nat.testBit_lt_two_pow z,Bool.or_false,decide_eq_true (by omega : i+1≥1)]
      simp

def Matches (x : Row) (n w : Nat) := ∀i : Nat, i<n → x (↑i)=w.testBit i

theorem tape {w : Nat} (h : Matches x n w) : Starts (input x) (n+2) (w <<< 2) := by
  intro i l
  rw [input,Nat.testBit_shiftLeft,if_neg (by omega)]
  by_cases a : 2≤i
  · rw [if_neg (by omega),decide_eq_true a,Bool.true_and,show (6:Int)+↑i-8=↑(i-2:Nat) by omega]
    exact h _ (by omega)
  rw [if_pos (by omega),decide_eq_false a,Bool.false_and]
  have b : i=0 ∨ i=1 := by omega
  rcases b with rfl|rfl <;> decide

theorem execute {w : Nat} (h : Matches x n w) (l : t≤n+1) :
    sample x t=(packed (w <<< 2) t).testBit 0 := by
  exact cone (pool x) (tape h) (i:=0) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
