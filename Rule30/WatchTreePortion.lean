import Rule30.WatchTreeVerify

namespace Rule30.Watched.Control.Edge.Descent.Tree
noncomputable section

theorem join8 (x d : Nat) :
    (x%2^(d+8)) >>> d + 256*(x >>> (d+8)) = x >>> d := by
  simp only [Nat.shiftRight_eq_div_pow,Nat.pow_add,Nat.mod_mul_right_div_self,
    ←Nat.div_div_eq_div_mul]
  exact Nat.mod_add_div _ _

theorem clip_block (x d : Nat) :
    block x % 2^(d+7)=block (x%2^d) := by
  rw [Nat.pow_add,Nat.mul_comm,block,block,Nat.mod_mul]
  simp only [show 2^7=128 by rfl,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by decide : 0 < 128)]
  rw [show 50/128=0 by decide,Nat.zero_add]

def Local (p : Bool) (t : Tree) (x : Nat) :=
  if p then
    if x.testBit 0 then 0<t.rank x
    else 0<t.rank (pass x) → fee x + t.rank (pass x) ≤ t.rank x
  else cost x + t.rank (drift x) ≤ t.rank x

def Range (p : Bool) (t : Tree) (d i : Nat) :=
  ∀ x, x%2^(d+8)=i → Local p t x

variable {p : Bool} {t : Tree} {n d i : Nat}

theorem checked (b : t.bounded n=true) (ok : portion p t d i=true) : Range p t d i := by
  rintro x rfl
  let r := x%2^(d+8)
  have src : t.rank x=(t.seek (d+8) r).rank (x >>> (d+8)) := by
    rw [rank_seek t (d+8) x,seek_match (initial _ _) t]
  have low := initial x (d+8) 0 (by omega)
  rw [portion,←low] at ok
  cases e : x.testBit 0 with
  | true =>
    simp only [e,if_true] at ok
    cases p with
    | true =>
      simp only [Local,if_true,e,src]
      simp only [if_true] at ok
      split at ok
      · rename_i a eq
        rw [show t.seek (d+8) r=leaf a from eq,rank]
        exact of_decide_eq_true ok
      contradiction
    | false =>
      simp only [Bool.false_eq_true,if_false] at ok
      have h : Match (block x) (block r) (d+15) := Match.same (clip_block x (d+8))
      have m : Match (pass (block x)) (pass (block r)) (d+11) := act_match 3 h
      obtain ⟨k,g⟩ := stays b (d+11) (pass (block r))
      have a := correct g ok (x >>> (d+8))
      have u : output (r >>> d) (x >>> (d+8))=pass (block x) >>> (d+11) := by
        rw [output,join8,show d+11=(7+d)+4 by omega,drop_pass (block x) (7+d),Nat.shiftRight_add (block x) 7 d]
        rw [show block x >>> 7=x by rw [Nat.shiftRight_eq_div_pow,block];omega]
      rw [u,←seek_match m,←rank_seek,←src] at a
      simpa [Local,drift,cost,accepts,e,Nat.add_comm] using a
  | false =>
    simp only [e,Bool.false_eq_true,if_false] at ok
    have m : Match (pass x) (pass r) (d+4) := act_match 3 (initial _ (d+8))
    obtain ⟨k,g⟩ := stays b (d+4) (pass r)
    have a := correct g ok (x >>> (d+8))
    have u : output (r >>> d) (x >>> (d+8))=pass x >>> (d+4) := by
      rw [output,join8,drop_pass x d]
    rw [u,←seek_match m,←rank_seek,←src] at a
    have fee_eq : fee (x%2^(d+8))=fee x := by
      rw [fee,fee,Nat.mod_mod_of_dvd _ (show 128∣2^(d+8) from
        Nat.pow_dvd_pow 2 (show 7≤d+8 by omega))]
    cases p with
    | false => simpa [Local,drift,cost,accepts,e] using a
    | true =>
      simp only [Local,e,if_true,Bool.false_eq_true,if_false]
      simp [accepts,fee_eq] at a
      omega

def Prefix (p : Bool) (t : Tree) (d i : Nat) :=
  ∀ x, x%2^d=i → Local p t x

theorem combine (a : Prefix p t (d+1) i)
    (b : Prefix p t (d+1) (i+2^d)) : Prefix p t d i := by
  intro x e
  have eq : x%2^(d+1)=i+2^d*(x/2^d%2) := by
    rw [Nat.pow_succ,Nat.mod_mul,e]
  rcases (show x/2^d%2=0 ∨ x/2^d%2=1 by omega) with q|q
  · exact a _ (by simpa [q] using eq)
  · exact b _ (by simpa [q] using eq)

def batch (p : Bool) (t : Tree) : Nat → Nat → Nat → Bool
  | 0,d,i => portion p t (d-8) i
  | h+1,d,i => batch p t h (d+1) i && batch p t h (d+1) (i+2^d)

theorem certify {h : Nat} (b : t.bounded n=true) (deep : 8≤d+h)
    (ok : batch p t h d i=true) : Prefix p t d i := by
  induction h generalizing d i with
  | zero =>
    have a := checked (d:=d-8) (p:=p) (i:=i) b ok
    unfold Range at a
    rw [Nat.sub_add_cancel (show 8≤d by omega)] at a
    exact a
  | succ h ih =>
    rw [batch,Bool.and_eq_true] at ok
    exact combine (ih (by omega) ok.1) (ih (by omega) ok.2)

theorem root (h : Prefix p t 0 0) (x : Nat) : Local p t x := h x (by simp;omega)

def makeBudget (b : t.bounded n=true) (ok : Prefix false t 0 0) : Budget n where
  rank := t.rank
  bound x := Nat.le_trans (within b x) (limit b)
  check x := root ok x

def makePace (b : t.bounded n=true) (ok : Prefix true t 0 0) : Pace n where
  rank := t.rank
  bound x := Nat.le_trans (within b x) (limit b)
  stop x h := by simpa [Local,h] using root ok x
  check x h := by simpa [Local,h] using root ok x

end
end Rule30.Watched.Control.Edge.Descent.Tree
