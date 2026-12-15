import Rule30.HiddenTileSprucePlate

/-! The low witness is determined by its forward image and the
known pair above the unknown interval. -/
namespace Rule30.HiddenTile.Spruce.Plate
open Watched.Control.Motion.Vault.Ray (walk hop_bit)
open Ruler (frame)
open Pine (Below)

variable {x y : Row} {j : Int} {t n m p k : Nat}

theorem previous (pair : Strip (frame x t) (j+↑m) 2 ((p>>>m)%4))
    (next : Strip (frame x (t+1)) j m (tick p)) :
    Strip (frame x t) j (m+2) p := by
  have high (i : Nat) (l : m≤i) (r : i<m+2) : frame x t (j+↑i)=p.testBit i := by
    have w := pair (i-m) (by omega)
    rw [show (4:Nat)=2^2 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (show i-m<2 by omega),Bool.true_and,show m+(i-m)=i by omega,
      show j+↑m+↑(i-m)=j+↑i by omega] at w
    exact w
  have down (r i : Nat) (hi : i<m+2) (l : m≤i+r) : frame x t (j+↑i)=p.testBit i := by
    induction r generalizing i with
    | zero => exact high i (by omega) hi
    | succ r ih =>
      by_cases e : m≤i
      · exact high i e hi
      have z := next i (by omega)
      rw [HiddenTile.advance,tick_bit,show j+↑i+1=j+↑(i+1) by omega,
        show j+↑i+2=j+↑(i+2) by omega,ih (i+1) (by omega) (by omega),
        ih (i+2) (by omega) (by omega),localRule,localRule] at z
      generalize (p.testBit (i+1) || p.testBit (i+2))=b at z
      cases b <;> simpa using z
  exact fun i hi => down m i hi (by omega)

theorem ahead (high : ∀i : Nat,m≤i → i<m+2*n → x (j+↑i)=p.testBit i)
    (l : m≤k) (u : k+2*t<m+2*n) :
    frame x t (j+↑k)=(walk p t).testBit k := by
  induction t generalizing k with
  | zero => rw [Ruler.origin,walk,high _ l (by omega)]
  | succ t ih =>
    rw [advance,walk,hop_bit,ih l (by omega),show j+↑k+1=j+↑(k+1) by omega,
      show j+↑k+2=j+↑(k+2) by omega,ih (by omega) (by omega),ih (by omega) (by omega)]

theorem determined (high : ∀i : Nat,m≤i → i<m+2*n → x (j+↑i)=p.testBit i)
    (done : Strip (frame x n) j m (walk p n)) : Strip x j m p := by
  induction n with
  | zero => rwa [Ruler.origin,walk] at done
  | succ n ih =>
    have a : Strip (frame x n) (j+↑m) 2 ((walk p n>>>m)%4) := by
      intro i hi
      rw [show (4:Nat)=2^2 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
        decide_eq_true hi,Bool.true_and,show j+↑m+↑i=j+↑(m+i:Nat) by omega,ahead high
          (by omega) (by omega)]
    have u := previous a done
    exact ih (fun i l r => high i l (by omega)) (fun i l => u i (by omega))

theorem after (g : Below x j (push j n y)) : Below (run x n) (j-↑n) y := by
  induction n generalizing y with
  | zero => rw [Int.natCast_zero,Int.sub_zero];exact g
  | succ n ih =>
    rw [push] at g
    rw [run,show j-↑(n+1)=j-↑n-1 by omega]
    exact (ih g).restore

theorem clock (g : Below x j (push j n y)) (l : t<n) :
    Strip (frame x t) (j-2-2*↑t) 2 (control t).toNat := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    rw [push] at g
    by_cases q : t<n
    · exact ih g q
    rw [show t=n by omega]
    intro i hi
    rw [frame,show j-2-2*↑n+↑i+↑n=j-↑n-2+↑i by omega,(after g).pair _ hi]

def Lower (x : Row) := Below x 1 (push 1 1834 stripe)

set_option exponentiation.threshold 5000

def alt : Nat → Nat
  | 0 => 0
  | n+1 => 2^2*alt n+2

theorem alt_bit {i : Nat} (l : i<2*n) : (alt n).testBit i=decide (i%2=1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [alt,Nat.testBit_two_pow_mul_add _ (show 2<2^2 by decide)]
    by_cases e : i<2
    · rw [if_pos e]
      rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> decide
    rw [if_neg e,ih (by omega),show (i-2)%2=i%2 by omega]

set_option maxRecDepth 10000 in
theorem goal (h : Lower x) :
    Strip (frame x 1834) (-7677) 4010 (2*((2^4010-1)/3)) := by
  have a := after h
  intro i hi
  rw [frame,a _ (by omega),stripe,
    show 2*((2^4010-1)/3)=alt 2005 by decide +kernel,alt_bit (by omega)]
  by_cases e : i%2=1
  · rw [decide_eq_true e,decide_eq_true (by omega)]
  rw [decide_eq_false e,decide_eq_false (by omega)]

theorem recover (h : Lower x) (l : n≤1834) (q : pins n p=true) :
    Strip (frame x (1834-n)) (-7677) (4010+2*n) p := by
  induction n generalizing p with
  | zero =>
    rw [pins,decide_eq_true_eq] at q
    intro i hi
    rw [Nat.sub_zero,goal h _ (by omega),←q,Nat.testBit_mod_two_pow,decide_eq_true
      (by omega : i<4010),Bool.true_and]
  | succ n ih =>
    rw [pins,Bool.and_eq_true,decide_eq_true_eq] at q
    have d := ih (by omega) q.2
    rw [show 1834-n=1834-(n+1)+1 by omega] at d
    rw [show 4010+2*(n+1)=4010+2*n+2 by omega]
    apply previous _ d
    rw [q.1,show 1833-n=1834-(n+1) by omega,
      show (-7677:Int)+↑(4010+2*n:Nat)=1-2-2*↑(1834-(n+1):Nat) by omega]
    exact clock h (by omega)

theorem data (h : Lower x) : Strip x (-7677) 7678 middle := by
  have a := recover h (by decide : 1834≤1834) checked
  rw [Nat.sub_self,Ruler.origin] at a
  exact a

end Rule30.HiddenTile.Spruce.Plate
