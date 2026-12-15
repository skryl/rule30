import Rule30.TwoSixValveArchiveState

/-!
A special placement of a Y-to-X transfer. The archived register
pair is (0,y). Its low symbol is 3 at y=0 and 5 otherwise. Replace
the low bit by the high bit, preserving every other data bit.
The resulting pair is (2,0) or (0,y) respectively.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board)
open Ray (Label)
open Track (Machine Port)
open Log (Entry)
open Square (Recover Seal)
variable {m : Nat}

def count (y : Nat) := if y=0 then 2 else 0
def revised (a : Entry m) (q : Label m) (y : Nat) : Entry m :=
  (q,(if y=0 then 4 else 3)::a.2.tail)

theorem least (y : Nat) : digit (Prime.pack 0 y) 0=if y=0 then 1 else 3 := by
  rw [Six.low]
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [Prime.incY]
    split at ih <;> simp only [Nat.succ_ne_zero,if_false] <;> omega

theorem stable_high (y i : Nat) :
    digit (Prime.pack (count y) y) (i+1)=digit (Prime.pack 0 y) (i+1) := by
  cases y with
  | zero =>
    have l := Nat.pow_pos (n:=i) (by decide : 0<6)
    have p : 4<6^(i+1) := by rw [Nat.pow_succ];omega
    change digit 4 (i+1)=digit 1 (i+1)
    rw [digit,digit,Nat.div_eq_of_lt p,Nat.div_eq_of_lt (by omega)]
  | succ y => rfl

variable {s : Board} {a : Entry m} {q : Label m} {v : Machine m}
variable {j y : Nat}

theorem represented (h : data a.2=digit (Prime.pack 0 y)) (q : Label m) :
    data (revised a q y).2=digit (Prime.pack (count y) y) := by
  funext i
  cases i with
  | zero =>
    change (if y=0 then 4 else 3)=_
    cases y with
    | zero => rfl
    | succ y => exact (least (y+1)).symm
  | succ i =>
    rw [stable_high,←h]
    change data a.2.tail i=data a.2 (i+1)
    cases a.2 <;> rfl

theorem allowed (h : data a.2=digit (Prime.pack 0 y)) (q : Label m) :
    Log.valid (revised a q y) :=
  ⟨by simp [revised],digits (represented h q)⟩

theorem low (y : Nat) (a : Entry m) (q : Label m) :
    (Dual.symbol (data (revised a q y).2 0)).testBit 0=decide (0<y) := by
  change (Dual.symbol (if y=0 then 4 else 3)).testBit 0=_
  cases y <;> simp <;> decide

private theorem form (s : Board) (j d : Nat) (ds : List Nat) (v : Machine m) (q : Label m) :
    Recover s j 1 (q,d::ds) v ↔ ∃ b u,
      Seal s (Log.address (Ray.ROM.length m) j) 1 (Dual.symbol d) b ∧
      Track.Pass s b (ds.map Dual.symbol) u ∧ v=⟨u,q,j,ds.length+1⟩ := by
  constructor
  · rintro ⟨d',ds',b,u,f,g,y,rfl⟩
    change Dual.symbol d::ds.map Dual.symbol=d'::ds' at f
    obtain ⟨rfl,rfl⟩ := List.cons.inj f
    exact ⟨_,_,g,y,rfl⟩
  rintro ⟨_,_,g,y,rfl⟩
  exact ⟨_,_,_,_,rfl,g,y,rfl⟩

theorem same_request (h : data a.2=digit (Prime.pack 0 y)) (x : 0<a.2.length) :
    Recover s j 1 (q,a.2) v ↔ Recover s j 1 (revised a q y) v := by
  have t : a.2=(if y=0 then 1 else 3)::a.2.tail := by
    have b := (congrFun h 0).trans (least y)
    rw [←b]
    cases z : a.2 with
    | nil => exact False.elim (by rw [z] at x;exact Nat.not_lt_zero _ x)
    | cons => rfl
  have e : (fun k => Log.target (Dual.symbol (if y=0 then 1 else 3)) (1+k))=
      (fun k => Log.target (Dual.symbol (if y=0 then 4 else 3)) (1+k)) := by
    funext k
    by_cases r : y=0
    · simp only [r,if_true]
      by_cases b : 1+k<3
      · have u : k=0 ∨ k=1 := by omega
        rcases u with rfl|rfl <;> rfl
      simp [Log.target,b]
    simp [r]
  conv => lhs;rw [t]
  rw [revised,form,form]
  simp only [Seal,e]

end Rule30.Two.Six.Valve.Archive
