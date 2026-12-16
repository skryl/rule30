import Rule30.CanalAncestryTest

/-!
A backward constraint on obtaining the three natural Canal vote pins.
Only the first 90 sites of the proposed 288-site interface are used.
The preceding eastern rows are unconstrained beyond Rule 30 itself.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot
open Ancestry Packet
set_option Elab.async false

abbrev Vote := Fin 8
def passes (m : Vote) := m.val=3 ∨ 5≤m.val
instance (m : Vote) : Decidable (passes m) := by unfold passes;infer_instance

def pins (m : Vote) :=
  2^23*(m.val.testBit 0).toNat+2^29*(m.val.testBit 1).toNat+2^40*(m.val.testBit 2).toNat

def limit (m : Vote) := [6,3,6,4,6,3,5,4][m.val]!
def width (i : Nat) := [90,87,80,74,65,57,48][i]!

/-- Each row lists forced prefixes at successive backward distances.
Zero fillers are outside the allowed range. -/
def value (m : Vote) (i : Nat) :=
  let words : List (List Nat) :=
    [[0x137825883d2e863e6e22f16, 0x627ed07e569bc12c41e974, 0xc98fc9d4713f683f2b4d,
      0x3048735cf64c7e4ea38, 0x1bce3394382439ae7, 0x19e10de7ede719c, 0xf789c989cf08],
     [0x137825883d2e863e6622f16, 0x627ed07e569bc12c2ee974, 0xc98fc9d4713f68199b4d,
      0x3048735cf64c7f0b158, 0, 0, 0],
     [0x137825883d2e863c6e22f16, 0x627ed07e569bc13c41e974, 0xc98fc9d4713f65df2b4d,
      0x3048735cf64c3321a38, 0x1bce339438161f1e7, 0x19e10de7f40972c, 0xf789c95fb4e8],
     [0x137825883d2e863c6622f16, 0x627ed07e569bc13c2ee974, 0xc98fc9d4713f65e99b4d,
      0x3048735cf64c32b0a38, 0x1bce33943816a06e7, 0, 0],
     [0x137825883d2e963e6e22f16, 0x627ed07e569b412c41e974, 0xc98fc9d4715f683f2b4d,
      0x3048735cf522be4ea38, 0x1bce33956ea439ae7, 0x19e10d446de719c, 0xf78ddc52cf08],
     [0x137825883d2e963e6622f16, 0x627ed07e569b412c2ee974, 0xc98fc9d4715f68199b4d,
      0x3048735cf522bf0b158, 0, 0, 0],
     [0x137825883d2e963c6e22f16, 0x627ed07e569b413c41e974, 0xc98fc9d4715f65df2b4d,
      0x3048735cf522d321a38, 0x1bce33956e8e1f1e7, 0x19e10d4479f209c, 0],
     [0x137825883d2e963c6622f16, 0x627ed07e569b413c2ee974, 0xc98fc9d4715f65e99b4d,
      0x3048735cf522d2b0a38, 0x1bce33956e8ea06e7, 0, 0]]
  (words[m.val]!)[i]!

def Exact (x : Row) (d : Int) (m : Vote) :=
  ∀ j : Fin 90,x (d+1+↑j.val)=(ground 8 (122-j.val) ^^ (pins m).testBit j.val)

variable {x : Row} {d : Int} {m : Vote} {p t i : Nat}

set_option maxHeartbeats 1400000 in
private theorem eastern : ∀ j : Fin 90,
    (0x137825883d2e863e6e22f16:Nat).testBit j.val=ground 8 (122-j.val) := by
  decide +kernel

theorem exact_iff :
    Exact x d m ↔ Has x (d+1) (width 0) (value m 0) := by
  have e : ∀ m : Vote,value m 0=0x137825883d2e863e6e22f16 ^^^ pins m := by decide +kernel
  rw [e]
  constructor
  · intro g j l
    rw [Nat.testBit_xor,g ⟨j,l⟩,eastern ⟨j,l⟩]
  intro g j
  rw [←g _ (show j.val<width 0 from j.isLt),Nat.testBit_xor,eastern j]

def valid (m : Vote) (i z : Nat) :=
  let y := pull (value m i) (width i) z
  let c := clock (10-i)
  !((y.testBit 0 == c) && (c || !y.testBit 1)) ||
    (decide (i+1≤limit m) && agree (width (i+1)) (y >>> 1) (value m (i+1)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem table : ∀ m : Vote,∀ i : Fin 6, i.val≤limit m → ∀ z : Fin 4,
    valid m i.val z.val=true := by decide +kernel

private theorem contract {s : Nat}
    (u : i<6) (l : i≤limit m) (g : Lower x d p) (q : Quiet x d (s+1))
    (phase : (p+(s+1)+i)%13=11)
    (h : Has (run x (s+1)) (d+1) (width i) (value m i)) :
    i+1≤limit m ∧ Has (run x s) (d+1) (width (i+1)) (value m (i+1)) := by
  obtain ⟨z,lz,ez⟩ := tailPair (run x s) (d+↑(width i))
  have r := reconstruct (x:=run x s) (b:=d) h ez
  have h0 := (wall g (show Quiet x d s from fun j jh => q j (by omega))).current
  have w : clock (p+s)=clock (10-i) := by
    rw [clock,clock,show (p+s)%13=(10-i)%13 by omega]
  rw [w] at h0
  let y := pull (value m i) (width i) z
  have good : ((y.testBit 0 == clock (10-i)) && (clock (10-i) || !y.testBit 1))=true := by
    rw [Bool.and_eq_true,beq_iff_eq]
    constructor
    · simpa only [Int.natCast_zero,Int.add_zero,h0] using r 0 (by omega)
    have v := q s (by omega)
    rw [hit] at v
    dsimp only [y]
    rw [r 1 (by omega),Int.natCast_one,←h0]
    cases a : run x s d <;> cases b : run x s (d+1) <;> simp [a,b] at *
  have z4 : z<4 := by simp at lz;omega
  have a := table m ⟨i,u⟩ l ⟨z,z4⟩
  dsimp only [valid] at a
  unfold y at good
  simp only [good,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at a
  have v : Has (run x s) (d+1) (width i+1) (y >>> 1) := by
    intro j hj
    rw [Nat.testBit_shiftRight]
    unfold y
    rw [r (1+j) (by omega)]
    congr 1;omega
  have order : ∀ i : Fin 6,width (i.val+1)≤width i.val+1 := by decide
  exact ⟨a.1,v.replace (order ⟨i,u⟩) a.2⟩

theorem forced (g : Lower x d p) (q : Quiet x d t) (phase : (p+t)%13=11)
    (h : Exact (run x t) d m) (l : i≤6) (u : i≤t) :
    i≤limit m ∧ Has (run x (t-i)) (d+1) (width i) (value m i) := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,exact_iff.mp h⟩
  | succ i ih =>
    obtain ⟨k,b⟩ := ih (by omega) (by omega)
    rw [show t-i=t-(i+1)+1 by omega] at b
    exact contract (by omega) k g (fun j e => q j (by omega))
      (by rw [show p+(t-(i+1)+1)+i=p+t by omega];exact phase) b

theorem deadline (g : Lower x d p) (q : Quiet x d t) (phase : (p+t)%13=11)
    (h : Exact (run x t) d m) (f : passes m) : t≤limit m ∧ limit m≤5 := by
  have e : ∀ m : Vote,passes m → limit m≤5 := by decide
  have v := (forced g q phase h (i:=min t 6) (by omega) (by omega)).1
  have b := e m f
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot
