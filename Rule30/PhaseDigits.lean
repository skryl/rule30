import Rule30.PhaseArithmetic

/-!
The physical taps of an integer code contain one binary digit each.
A low-to-high scan removes the bias using the lower digits. At a
countdown exit, raw Rule 30 performs a zero test on the same taps.
-/
namespace Rule30.Ruler.Memory
open Packet
open Exit (clock engine path interval)

def loc (i : Nat) := site (engine.tap i)

theorem below (i : Nat) : loc i < 0 := by unfold loc site; omega

theorem order (i : Nat) : loc (i+1) < loc i := by
  have := engine.grows i
  unfold loc site
  omega

def Diff (x y : Row) (j : Int) (b : Bool) :=
  (∀ k > j, x k = y k) ∧ x j = (y j ^^ b)

variable {x y : Row} {j : Int} {b : Bool}

theorem Diff.symm (e : Diff x y j b) : Diff y x j b := by
  refine ⟨fun k hk => (e.1 _ hk).symm,?_⟩
  rw [e.2]
  cases b <;> simp

theorem Diff.future (e : Diff x y j b) (t : Nat) : Diff (frame x t) (frame y t) j b := by
  cases b
  · have eq : ∀ k ≥ j, x k = y k := by
      intro k hk
      by_cases z : k=j
      · simp [z,e.2]
      exact e.1 k (by omega)
    exact ⟨fun k hk => same eq t k (by omega),by simp [same eq t j (by omega)]⟩
  · have edge : Rightmost x y j := ⟨by simp [e.2],e.1⟩
    have nt := front edge t
    exact ⟨nt.2,(show ∀ a b : Bool, a ≠ b → a = (b ^^ true) by decide) _ _ nt.1⟩

theorem Diff.reverse {t : Nat} (r : Right x y) (e : Diff (frame x t) (frame y t) j b) :
    Diff x y j b := by
  have eq (i : Int) (hi : j < i) : x i = y i := by
    apply Decidable.byContradiction
    intro h
    obtain ⟨k,hk⟩ := exists_rightmost (x:=x) (y:=y) (r:=0)
      (fun p => h (congrFun p _)) (fun k l => r k (by omega))
    have ge : i ≤ k := by
      by_cases lt : k < i
      · exact False.elim (h (hk.2 i lt))
      omega
    exact (front hk t).1 (e.1 k (by omega))
  refine ⟨eq,?_⟩
  let a := x j ^^ y j
  have p : Diff x y j a := ⟨eq,by unfold a;cases x j <;> cases y j <;> rfl⟩
  have v := (p.future t).2
  rw [e.2] at v
  have ab : a = b := (show ∀ x a b : Bool, (x ^^ b) = (x ^^ a) → a=b by decide) _ _ _ v
  rw [← ab]
  exact p.2

theorem shift_nat (i n : Nat) :
    Diff (phase (↑(2^i:Nat)*(n:Int))) clock (loc i) (decide (n%2=1)) := by
  rw [← Int.natCast_mul,positive]
  have dur : 384*(2^i*n) = engine.spacing i*n+0 := by
    change 384*(2^i*n) = 12*(32*2^i)*n+0
    rw [← Nat.mul_assoc,← Nat.mul_assoc];rfl
  rw [dur]
  have h := engine.intact i n 0
  have p := engine.parity i n 0
  rw [origin] at h p
  exact ⟨h,p⟩

theorem shift_zero (i : Nat) (m : Int) :
    Diff (phase (↑(2^i:Nat)*m)) clock (loc i) (decide (m%2=1)) := by
  by_cases pos : 0 ≤ m
  · have p := shift_nat i m.toNat
    rw [Int.toNat_of_nonneg pos,show (decide (m.toNat%2=1))=decide (m%2=1) by
      simp only [decide_eq_decide]; omega] at p
    exact p
  let n := (-m).toNat
  let d := (2^i:Nat)*n
  apply Diff.reverse (t:=384*d) (right _)
  rw [moves,show (↑(2^i:Nat)*m+(d:Int))=0 by
    unfold d;rw [Int.natCast_mul,← Int.mul_add,show m+(n:Int)=0 by unfold n; omega];simp,at_zero]
  have p := (shift_nat i n).symm
  rw [← Int.natCast_mul,positive,show (decide (n%2=1))=decide (m%2=1) by
    simp only [decide_eq_decide];unfold n; omega] at p
  exact p

theorem shift (i : Nat) (a m : Int) :
    Diff (phase (a+↑(2^i:Nat)*m)) (phase a) (loc i) (decide (m%2=1)) := by
  have p := shift_zero i m
  rw [← at_zero] at p
  by_cases pos : 0 ≤ a
  · have e := p.future (384*a.toNat)
    rw [moves,moves,Int.toNat_of_nonneg pos,Int.zero_add,Int.add_comm] at e
    exact e
  apply Diff.reverse (t:=384*(-a).toNat) (fun j h => (right _ _ h).trans (right _ _ h).symm)
  rw [moves,moves,Int.toNat_of_nonneg (by omega),
    show a+↑(2^i:Nat)*m+-a=↑(2^i:Nat)*m by omega,Int.add_right_neg]
  exact p

def scan (x : Row) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let d := scan x i
    if x (loc i) = phase d (loc i) then d else d + 2^i

theorem small (x : Row) (i : Nat) : scan x i < 2^i := by
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    rw [scan,Nat.pow_succ]
    split <;> omega

theorem residue {z : Int} (h : Holds x z) (i : Nat) :
    ∃ m : Int, z = ↑(scan x i)+↑(2^i:Nat)*m := by
  induction i with
  | zero => exact ⟨z,by simp [scan]⟩
  | succ i ih =>
    obtain ⟨m,hm⟩ := ih
    have rd := h _ (below i)
    rw [hm,(shift i _ _).2] at rd
    refine ⟨m/2,?_⟩
    rw [scan,Nat.pow_succ,Int.natCast_mul,Int.mul_assoc]
    by_cases odd : m%2=1
    · rw [decide_eq_true odd] at rd
      rw [if_neg (by simp [rd]),Int.natCast_add,Int.add_assoc,
        show ∀ a b : Int, a+a*b=a*(1+b) from fun a b => by rw [Int.mul_add,Int.mul_one],
        show (1:Int)+↑(2:Nat)*(m/2)=m by omega]
      exact hm
    · rw [decide_eq_false odd] at rd
      simp only [Bool.xor_false] at rd
      rw [if_pos rd,show (↑(2:Nat):Int)*(m/2)=m by omega]
      exact hm

def signedScan (x : Row) (i : Nat) : Int :=
  let d := scan x i
  if 2*d < 2^i then ↑d else (d:Int)-↑(2^i:Nat)

theorem signedScan_ok {z : Int} (h : Holds x z) (i : Nat) (sz : 2*z.natAbs < 2^i) :
    signedScan x i = z := by
  obtain ⟨m,hm⟩ := residue h i
  have lo := small x i
  have range : -1 ≤ m ∧ m ≤ 0 := by
    have p : (0:Int) ≤ ↑(2^i:Nat) := by omega
    constructor
    · by_cases low : m ≤ -2
      · have r := Int.mul_le_mul_of_nonneg_left low p
        omega
      omega
    · by_cases high : 1 ≤ m
      · have r := Int.mul_le_mul_of_nonneg_left high p
        omega
      omega
  have : m = -1 ∨ m = 0 := by omega
  unfold signedScan
  dsimp only
  rcases this with rfl | rfl <;> split <;> omega

def probe (x : Row) (i : Nat) := frame x (interval (engine.tap i)) (loc i)

theorem xor (head : Has x 0 27 (path b 0)) (i : Nat) (m : Int) (e : Holds x (↑(2^i:Nat)*m)) :
    probe x i = (b ^^ decide (m%2=1)) := by
  have p := shift_zero i m
  apply Exit.mix _ _ _ _ head
  · intro j hj hj'
    rw [e j hj',p.1 j hj]
    exact if_pos hj'
  · change x (loc i) = (background (loc i) ^^ _)
    rw [e _ (below i),p.2]
    exact congrArg (fun a => a ^^ decide (m%2=1)) (if_pos (below i))

def quiet (x : Row) (b : Bool) (i : Nat) := ∀ k < i, probe x k = b

theorem quiet_iff {z : Int} (head : Has x 0 27 (path b 0)) (e : Holds x z) (i : Nat) :
    quiet x b i ↔ ∃ m : Int, z=↑(2^i:Nat)*m := by
  induction i with
  | zero => exact ⟨fun _ => ⟨z,by simp⟩,fun _ _ h => False.elim (by omega)⟩
  | succ i ih =>
    constructor
    · intro h
      obtain ⟨m,rfl⟩ := ih.mp (fun k h' => h k (by omega))
      have r := xor head i m e
      rw [h i (by omega)] at r
      have even : ¬ m%2=1 := by
        intro o
        rw [decide_eq_true o] at r
        cases b <;> contradiction
      refine ⟨m/2,?_⟩
      rw [Nat.pow_succ,Int.natCast_mul,Int.mul_assoc,show (↑(2:Nat):Int)*(m/2)=m by omega]
    · rintro ⟨m,h⟩ k hk
      rw [Nat.pow_succ,Int.natCast_mul,Int.mul_assoc] at h
      by_cases lt : k < i
      · exact ih.mpr ⟨_,h⟩ k lt
      rw [show k=i by omega]
      rw [h] at e
      rw [xor head i _ e,decide_eq_false (by omega),Bool.xor_false]

theorem zero_iff {z : Int} (head : Has x 0 27 (path b 0)) (e : Holds x z)
    (i : Nat) (sz : z.natAbs < 2^i) : quiet x b i ↔ z = 0 := by
  rw [quiet_iff head e]
  constructor
  · rintro ⟨m,hm⟩
    have p : (0:Int) ≤ ↑(2^i:Nat) := by omega
    by_cases pos : 1 ≤ m
    · have := Int.mul_le_mul_of_nonneg_left pos p
      omega
    by_cases neg : m ≤ -1
    · have := Int.mul_le_mul_of_nonneg_left neg p
      omega
    rw [show m=0 by omega,Int.mul_zero] at hm
    exact hm
  · intro h
    exact ⟨0,by simp [h]⟩

theorem compare {u : List Weighted.Op} {h : Int} {n : Nat} (m : Int)
    (e : Square.Effect u 1 1 n h) (i : Nat) (sz : (m+h).natAbs < 2^i) :
    let x := encode m u
    let d := 384*count n h
    (∀ k < i, let t := d+interval (engine.tap k)
              run x t (loc k+↑t) = false) ↔ m+h = 0 := by
  obtain ⟨p,q⟩ := result m e
  have z := zero_iff q p i sz
  unfold quiet probe at z
  simp only [← add] at z
  exact z

open Balance (Sign height)

theorem balanced (w : List Sign) (i : Nat) (sz : w.length < 2^i) :
    let x := encode 0 (Balance.pass w)
    let d := 384*count (2*w.length) (height w)
    (∀ k < i, let t := d+interval (engine.tap k)
              run x t (loc k+↑t) = false) ↔ w.count .pos = w.count .neg := by
  have e : Square.Effect (Balance.pass w) 1 1 (2*w.length) (height w) :=
    Square.pass_effect w 1
  have h := Balance.bounds w
  have z := compare 0 e i (by omega)
  rw [show (0 + height w = 0) ↔ w.count .pos = w.count .neg by unfold height;omega] at z
  exact z
end Rule30.Ruler.Memory
