import Rule30.GridRevisitPhaseDelayClock

/-!
Toward a continuous detector. Check stationary observations inside
one command, including the end where the incoming pulse has already
entered the command's upper edge. Certificates keep eastern endings
open and can restart whenever enough of the common prefix remains.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
open HiddenFollow.Phase
open HiddenTile (Strip)
open Ruler (frame)
open Packet (Has evolve agree)
open Plan.Packed (update)

def pattern (d : Bool) := if d then 95575 else 26882
def Mark (x : Row) (j : Int) (d : Bool) := Strip x j 17 (pattern d)
def point (k : Nat) := 519+k
def clear (q k : Nat) :=
  let w := (q >>> point k)%2^17
  decide (w≠95575 ∧ w≠26882)

inductive Test
  | last
  | panel (a : Unary.Op)

def horizon (a : Unary.Op) := if a=.hold then 1460 else 2701

def Test.margin : Test → Nat
  | .last => 536
  | .panel _ => 0

def Test.accept : Test → Nat → Nat → Bool
  | .last,r,q => clear q r
  | .panel a,r,q => agree r q (Unary.body a (30+(horizon a-r)))

def scan (b : Test) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,r,a => b.accept r a && scan b k (r-1) (update 1 a)

def chart (b : Test) : List Nat → Nat → Nat → Nat → Nat → Bool
  | [],r,n,a,_ => decide (b.margin+r+r≤n) && scan b r r a
  | k::v,r,n,a,c =>
    let w := c%4096
    let q := evolve a k
    decide (k≤r ∧ b.margin+r+k≤n) && scan b k r a &&
      TagRelay.Sixteen.Ending.check w q k n a 0xffffffffffffffff (c >>> 12) &&
      chart b v (r-k) w q (c >>> (12+67*k))

def Safe (x : Row) (r t : Nat) (b : Test) :=
  ∀i,i<t → ∃q,Has (frame x i) 0 (b.margin+(r-i)) q ∧ b.accept (r-i) q=true

variable {x : Row} {n a r t c : Nat} {v : List Nat} {b : Test}

theorem checked (h : Has x 0 n a) (u : scan b t r a=true)
    (l : t≤r) (m : b.margin+r+t≤n) : Safe x r t b := by
  induction t generalizing x n a r with
  | zero => intro i e;omega
  | succ t ih =>
    rw [scan,Bool.and_eq_true] at u
    intro i e
    cases i with
    | zero =>
      rw [Ruler.origin]
      exact ⟨a,fun k g => h k (by omega),u.1⟩
    | succ i =>
      have g : Has (frame x 1) 0 (n-2) (update 1 a) := by
        intro k z
        rw [frame,show (0:Int)+↑k+↑(1:Nat)=0+↑(1:Nat)+↑k by omega]
        exact h.after 1 (m:=n-2) (by omega) k z
      rw [Nat.add_comm i 1,Ruler.add,←Nat.sub_sub]
      exact ih g u.2 (by omega) (by omega) i (by omega)

theorem certificate (h : Has x 0 n a) (u : chart b v r n a c=true) : Safe x r r b := by
  induction v generalizing x n a c r with
  | nil =>
    rw [chart,Bool.and_eq_true,decide_eq_true_eq] at u
    exact checked h u.2 (Nat.le_refl _) u.1
  | cons k v ih =>
    simp only [chart,Bool.and_eq_true,decide_eq_true_eq] at u
    obtain ⟨⟨⟨⟨l,m⟩,p⟩,q⟩,z⟩ := u
    intro i e
    by_cases g : i<k
    · exact checked h p l m i g
    have a1 := ((TagRelay.Sixteen.Ending.begin h).advance q).1
    have a2 := ih a1 z (i-k) (by omega)
    rwa [←Ruler.add,show k+(i-k)=i by omega,show r-k-(i-k)=r-i by omega] at a2

theorem absent (h : Safe x r r .last) (l : t<r) (d : Bool) :
    ¬Mark (frame x t) (↑(point (r-t):Nat)) d := by
  obtain ⟨q,g,w⟩ := h t l
  rw [Test.accept,clear] at w
  rw [decide_eq_true_eq] at w
  intro y
  have z : (q >>> point (r-t))%2^17=pattern d := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    by_cases s : k<17
    · rw [decide_eq_true s,Bool.true_and,g _ (by change _<536+_;unfold point;omega),
        Int.zero_add,Int.natCast_add,y _ s]
    rw [decide_eq_false s,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show pattern d<2^17 by cases d <;> decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  cases d
  · exact w.2 z
  exact w.1 z

theorem shield {op : Unary.Op} (h : Safe x (horizon op) (horizon op) (.panel op))
    (l : t<horizon op) (k : Nat) (g : k<horizon op-t) :
    frame x t k=(Unary.body op (30+t)).testBit k := by
  obtain ⟨q,a,b⟩ := h t l
  rw [Test.accept,show horizon op-(horizon op-t)=t by omega] at b
  rw [Test.margin,Nat.zero_add] at a
  have z := (a.replace (Nat.le_refl _) b) k g
  rwa [Int.zero_add,eq_comm] at z

end Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
