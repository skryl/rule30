import Rule30.RulerExit

/-!
An injective integer code on fixed periodic tails. One autonomous period
increments the integer with no width bound. Negative phases are obtained
by exact inversion. The inverse cannot alter infinitely much of the left
tail because each temporal phase of B contains a synchronizing 010.
-/
namespace Rule30.Ruler.Memory
open Packet
open Weighted (code pad)
open Preload (Before)

def Right (x y : Row) := ∀ j ≥ 0, x j = y j
variable {x y : Row} {t : Nat}

def pair (x : Row) := (x 0).toNat + 2*(x 1).toNat

def pre (x y : Row) : Row := fun j =>
  if j < 0 then Preload.pre (pair x) (fun i => y (site i)) (-1-j).toNat
  else x j

private theorem border (x y : Row) : Has (pre x y) 0 2 (pair x) := by
  intro i hi
  rw [pre,if_neg (by omega),pair]
  have eq : ∀ a b : Bool, (a.toNat+2*b.toNat).testBit 0 = a ∧
      (a.toNat+2*b.toNat).testBit 1 = b := by decide
  rcases (show i = 0 ∨ i = 1 by omega) with e|e
  · rw [e]
    exact (eq (x 0) (x 1)).1
  · rw [e]
    exact (eq (x 0) (x 1)).2

private theorem back (h : Right y (frame x 1)) : frame (pre x y) 1 = y := by
  funext j
  by_cases neg : j < 0
  · let n := (-1-j).toNat
    have initial : Before (pre x y) 0 (n+1) (Preload.pre (pair x) (fun i => y (site i))) := by
      intro i hi
      rw [pre,if_pos (by omega),show (-1-((0:Int)-1-↑i)).toNat=i by omega]
    have hit := initial.next (border x y) n (by omega)
    rw [site,show (-1:Int)-↑n = j by unfold n;omega,
      show (0:Int)+1-1-↑n = j+↑(1:Nat) by unfold n; omega] at hit
    exact hit
  · have eq : Right (pre x y) x := fun i hi => if_neg (by omega)
    exact (same eq 1 j (by omega)).trans (h j (by omega)).symm

def undo (x : Row) : Nat → Row → Row
  | 0, y => y
  | k+1, y => undo x k (pre (frame x k) y)

theorem rewind (h : Right y (frame x t)) :
    Right (undo x t y) x ∧ frame (undo x t y) t = y := by
  induction t generalizing y with
  | zero =>
    rw [origin] at h
    exact ⟨h,origin _⟩
  | succ t ih =>
    have eq : Right (pre (frame x t) y) (frame x t) := fun j hj => if_neg (by omega)
    obtain ⟨head,out⟩ := ih eq
    rw [undo,add,out]
    rw [add] at h
    exact ⟨head,back h⟩

private def cells := Plan.Packed.join 1 20 (code pad) CountRail.guard
private def stop (r : Fin 12) : Nat := [3,9,4,0,1,6,13,8,0,10,0,16][r.val]!

private theorem pattern : ∀ r : Fin 12,
    stop r+3 ≤ 20 ∧ agree 3 (evolve cells r.val >>> stop r) 2 = true := by
  decide +kernel

private theorem tile (k : Int) : Has background (20*k) 20 (code pad) := by
  intro i hi
  rw [background,show ((20*k+↑i)%20).toNat = i by omega]

private theorem mark (t : Nat) (a : Int) :
    ∃ j, a-22 ≤ j ∧ j+2 < a ∧ Has (frame background t) j 3 2 := by
  let r : Fin 12 := ⟨t%12,by omega⟩
  let k := (a-↑(stop r)-3)/20
  have h := pattern r
  refine ⟨20*k+↑(stop r),by unfold k; omega,by unfold k;omega,?_⟩
  have one := tile (k+1)
  have two := tile (k+2)
  rw [show 20*(k+2)=20*(k+1)+↑(20:Nat) by omega] at two
  have both := one.append two
  rw [show 20*(k+1)=20*k+↑(20:Nat) by omega] at both
  have triple : Has background (20*k) 60 cells := (tile k).append both
  rw [show t = 12*(t/12)+r.val by unfold r; dsimp only; omega,add,steady]
  have out := triple.after (m:=20) r.val (by omega)
  apply Has.replace (n:=3) (a:=evolve cells r.val >>> stop r) _ (Nat.le_refl _) h.2
  intro i hi
  rw [Nat.testBit_shiftRight,out _ (by omega),frame]
  congr 1
  omega

private theorem fence {j : Int} (h : Has (frame x 1) j 3 2) : x j = true := by
  have a : false = (x j ^^ (x (j+1) || x (j+2))) := by
    have z := h 0 (by decide)
    unfold frame at z
    simp only [run,step,localRule,Int.natCast_zero,Int.natCast_one,
      Int.add_zero,Int.add_sub_cancel,show j+1+1 = j+2 by omega] at z
    exact z
  have b : true = (x (j+1) ^^ (x (j+2) || x (j+3))) := by
    have z := h 1 (by decide)
    unfold frame at z
    simp only [run,step,localRule,Int.natCast_one,Int.add_sub_cancel,
      show j+1+1+1=j+3 by omega,show j+1+1 = j+2 by omega] at z
    rw [show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at z
    exact z
  have c : false = (x (j+2) ^^ (x (j+3) || x (j+4))) := by
    have z := h 2 (by decide)
    unfold frame at z
    simp only [run,step,localRule,Int.natCast_one,show (↑(2:Nat):Int)=2 by omega,
      Int.add_sub_cancel,show j+2+1+1=j+4 by omega,show j+2+1=j+3 by omega] at z
    rw [show j+3-1=j+2 by omega,show j+3+1=j+4 by omega] at z
    exact z
  exact (show ∀ p q r s t : Bool, false = (p ^^ (q||r)) →
      true = (q ^^ (r||s)) → false = (r ^^ (s||t)) → p = true by decide) _ _ _ _ _ a b c

private theorem previous {a j : Int}
    (eq : ∀ i < a, frame x 1 i = frame y 1 i)
    (hj : j+2 < a) (z : Has (frame y 1) j 3 2) : ∀ i ≤ j, x i = y i := by
  have p := fence z
  have p' : x j = true := fence (j:=j) (by
    intro i hi
    rw [eq _ (by omega),z _ hi])
  intro i hi
  induction h : (j-i).toNat using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases endAt : i = j
    · rw [endAt,p,p']
    have hs := eq i (by omega)
    unfold frame at hs
    simp only [run,step,localRule,Int.natCast_one,Int.add_sub_cancel] at hs
    by_cases prev : i+1 = j
    · rw [prev,p,p',Bool.true_or,Bool.true_or] at hs
      simpa using hs
    have one := ih _ (show (j-(i+1)).toNat < n by omega) (i+1) (by omega) rfl
    have two := ih _ (show (j-(i+1+1)).toNat < n by omega) (i+1+1) (by omega) rfl
    rw [one,two] at hs
    simpa using hs

/-- A uniform bound for the rate of inverse propagation through B. -/
theorem backward {a : Int} (h : ∀ j < a, frame x t j = frame background t j) :
    ∀ j < a-22*↑t, x j = background j := by
  induction t generalizing a with
  | zero => simpa [origin] using h
  | succ t ih =>
    obtain ⟨j,lo,hi,z⟩ := mark (t+1) a
    rw [add] at z
    have eq (i : Int) (lt : i < a) : frame (frame x t) 1 i = frame (frame background t) 1 i := by
      rw [← add,← add]
      exact h _ lt
    have next := previous eq hi z
    intro i lt
    exact ih (a:=a-22) (fun k hk => next k (by omega)) _ (by omega)


open Exit (clock engine)

private theorem sameRight (n : Nat) : Right (frame clock (384*n)) clock := by
  have h := engine.intact 0 n 0
  rw [origin,show engine.spacing 0*n+0=384*n by rfl] at h
  exact fun j hj => h j (by unfold site; omega)

def past : Nat → Row
  | 0 => clock
  | n+1 => undo clock 384 (past n)

private theorem right_past (n : Nat) : Right (past n) clock := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    have h : Right (past n) (frame clock 384) :=
      fun j hj => (ih j hj).trans ((sameRight 1) j hj).symm
    exact (rewind h).1

private theorem oneStep (n : Nat) : frame (past (n+1)) 384 = past n := by
  have h : Right (past n) (frame clock 384) :=
    fun j hj => (right_past _ j hj).trans ((sameRight 1) j hj).symm
  exact (rewind h).2

theorem past_steps (n : Nat) : frame (past n) (384*n) = clock := by
  induction n with
  | zero => exact origin clock
  | succ n ih =>
    rw [show 384*(n+1)=384+384*n by omega,add,oneStep,ih]

def phase (z : Int) := if 0 ≤ z then frame clock (384*z.toNat) else past (-z).toNat

theorem positive (n : Nat) : phase n = frame clock (384*n) := by simp [phase]

theorem negative (n : Nat) : phase (-↑n) = past n := by
  by_cases z : n = 0
  · simp [z,phase,origin,past]
  rw [phase,if_neg (by omega),show (- -↑n : Int).toNat = n by omega]

theorem at_zero : phase 0 = clock := by simp [phase,origin]

theorem right (z : Int) : Right (phase z) clock := by
  unfold phase
  split
  · exact sameRight _
  · exact right_past _

theorem increment (z : Int) : frame (phase z) 384 = phase (z+1) := by
  by_cases pos : 0 ≤ z
  · rw [phase,if_pos pos,← add,phase,if_pos (by omega),
      show 384*z.toNat+384=384*(z+1).toNat by omega]
  let n := (-(z+1)).toNat
  have eq : z = -(↑(n+1):Int) := by unfold n; omega
  rw [eq,negative,oneStep,show -(↑(n+1):Int)+1 = -↑n by omega,negative]

theorem moves (z : Int) (n : Nat) : frame (phase z) (384*n) = phase (z+↑n) := by
  induction n with
  | zero => simp [origin]
  | succ n ih =>
    rw [Nat.mul_succ,add,ih,increment,show z+↑n+1 = z+↑(n+1) by omega]

theorem finite (z : Int) :
    ∀ j < (-8448:Int)*↑z.natAbs, phase z j = background j := by
  intro j hj
  by_cases pos : 0 ≤ z
  · rw [phase,if_pos pos]
    have eq : frame clock (384*z.toNat) j = frame background (384*z.toNat) j :=
      light_cone (fun i lo hi => if_pos (by omega))
    rw [eq,show 384*z.toNat = 12*(32*z.toNat) by omega,steady]
  rw [phase,if_neg pos]
  apply backward (t:=384*(-z).toNat) (a:=0) _ j (by omega)
  rw [past_steps,show 384*(-z).toNat = 12*(32*(-z).toNat) by omega,steady]
  exact fun i hi => if_pos hi

theorem marker (n : Nat) :
    Has (phase n) (-640*↑n) 16 (trit.state 1) ∧
    ∀ j < (-640:Int)*↑n, phase n j = background j := by
  have z := advance engine.launch (32*n)
  change Weighted.Ready (run clock (12*(32*n))) (0+↑(12*(32*n))-20*↑(32*n)) 1 [] at z
  rw [show 12*(32*n)=384*n by omega] at z
  rw [positive]
  constructor
  · intro i hi
    rw [z.reg i hi,frame]
    congr 1
    omega
  · intro j hj
    let k := ((-640:Int)*↑n-1-j)/20
    let i := (j%20).toNat
    have h := z.tape k.toNat i (by unfold i;omega)
    rw [frame,background,← show i = (j%20).toNat by rfl,h]
    congr 1
    unfold k i
    omega

private theorem unequal (m n : Nat) (h : m < n) : phase m ≠ phase n := by
  intro e
  have z := (marker n).1 14 (by decide)
  rw [← e,(marker m).2 _ (by omega),background,
    show ((-640*↑n+(↑(14:Nat):Int))%20).toNat=14 by omega] at z
  contradiction

theorem injective {a b : Int} (e : phase a = phase b) : a = b := by
  let n := a.natAbs+b.natAbs
  have r := congrArg (fun w => frame w (384*n)) e
  change frame (phase a) (384*n) = frame (phase b) (384*n) at r
  let k := (a+↑n).toNat
  let l := (b+↑n).toNat
  have A : a+↑n=↑k := by unfold n k; omega
  have B : b+↑n=↑l := by unfold n l; omega
  rw [moves,moves,A,B] at r
  by_cases lt : k < l
  · exact False.elim (unequal _ _ lt r)
  by_cases lt : l < k
  · exact False.elim (unequal _ _ lt r.symm)
  omega

def Holds (x : Row) (z : Int) := ∀ j < 0, x j = phase z j

theorem unique {a b : Int} (p : Holds x a) (q : Holds x b) : a = b := by
  apply injective
  funext j
  by_cases neg : j < 0
  · exact (p _ neg).symm.trans (q _ neg)
  exact (right a j (by omega)).trans (right b j (by omega)).symm

/-- A sufficient decoding width when both signs are possible. -/
def matchesAt (x : Row) (n : Nat) (z : Int) :=
  decide (∀ i : Fin (8448*n), x (site i.val) = phase z (site i.val))

theorem match_iff {a z : Int} {n : Nat} (h : Holds x a) (ha : a.natAbs ≤ n)
    (hz : z.natAbs ≤ n) : matchesAt x n z = true ↔ a = z := by
  rw [matchesAt,decide_eq_true_eq]
  constructor
  · intro p
    apply unique h
    intro j hj
    rw [h _ hj]
    by_cases near : -1-j < (8448:Int)*↑n
    · have eq := p ⟨(-1-j).toNat,by omega⟩
      simp only [site,show (-1:Int)-↑(-1-j).toNat=j by omega] at eq
      exact (h j hj).symm.trans eq
    rw [finite _ _ (by omega),finite _ _ (by omega)]
  · intro e i
    rw [← e]
    exact h _ (by unfold site; omega)

def find (x : Row) (n : Nat) : Nat → Int
  | 0 => -(n:Int)
  | i+1 => if matchesAt x n (↑(i+1)-n) then ↑(i+1)-n else find x n i

def decode (x : Row) (n : Nat) := find x n (2*n)

theorem decode_ok {a : Int} (h : Holds x a) {n : Nat} (ha : a.natAbs ≤ n) :
    decode x n = a := by
  have aux (i : Nat) (hi : i ≤ 2*n) (lo : a+↑n ≤ (i:Int)) : find x n i = a := by
    induction i with
    | zero => rw [find];omega
    | succ i ih =>
      have eq := match_iff (z:=↑(i+1)-n) h ha (by omega)
      rw [find]
      split
      · rename_i yes; exact (eq.mp yes).symm
      · rename_i no
        have neq := mt eq.mpr no
        exact ih (by omega) (by omega)
  exact aux _ (Nat.le_refl _) (by omega)

end Rule30.Ruler.Memory
