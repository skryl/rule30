import Rule30.WatchHeadCompareResult

/-!
The chosen comparison repeats at translated positions. This uses a
finite right suffix, without returning the growing left exterior.
Both amounts at a repeat are recovered from the actual extreme ones.
-/
namespace Rule30.HeadCompare
open HeadBalances (Counts Holds Form)
open Ruler (frame)

theorem Path.shift {v w : Row} {j d : Int} {a : Nat} {x y z r e : Bool}
    (h : Path v j a x y z r e) (same : ∀ i≥j, w (i+d)=v i) :
    Path w (j+d) a x y z r e := by
  constructor
  · intro i hi
    rw [show j+d+↑i=j+↑i+d by omega,same _ (by omega),h.packet i hi]
  · intro i l g
    rw [←show i-d+d=i by omega,same _ (by omega)]
    exact h.clear _ (by omega) (by omega)
  intro i hi
  rw [show j+d+17+2*↑(ticks a)+↑i=j+17+2*↑(ticks a)+↑i+d by omega,
    same _ (by omega),h.flag i hi]

private theorem motion (s : Counts) (n : Nat) :
    (s.iterate (2*n)).left=s.left-1024*n ∧
    (s.iterate (2*n)).right=s.right+1024*n := by
  induction n with
  | zero => simp [Counts.iterate]
  | succ n ih =>
    let w := s.iterate (2*n)
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,Counts.iterate,Counts.iterate,
      w.next.edges.1,w.next.edges.2,w.edges.1,w.edges.2]
    unfold w
    omega

namespace Case
variable (c : Case)

def size := (c.prior.right+6-(c.start-512)).toNat
def laps (n : Nat) := n * HeadBoundary.power c.size
def offset (n : Nat) := 1024*c.laps n
def old (n : Nat) := c.prior.iterate (2*c.laps n)
def new (n : Nat) := c.now.iterate (2*c.laps n)

theorem grows (n : Nat) : n≤c.laps n := by
  have p : 0<HeadBoundary.power c.size := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  exact Nat.le_mul_of_pos_right _ p

private theorem returns (n : Nat) (i : Int) (hi : c.start-512≤i) :
    frame c.seed (n*HeadBoundary.power c.size) i=c.seed i := by
  induction n with
  | zero => rw [Nat.zero_mul,Ruler.origin]
  | succ n ih =>
    have h (k : Int) (l : c.start-512+↑c.size≤k) : c.seed k=false :=
      (Form.right c.initial).2 k (by unfold size at l;omega)
    rw [Nat.succ_mul,frame,HeadBoundary.returns c.size h _ _ hi]
    exact ih

theorem again (n : Nat) (i : Int) (hi : c.start-512≤i) :
    frame c.seed (c.offset n) i=c.seed i := by
  rw [offset,laps,←Nat.mul_assoc]
  exact c.returns _ i hi

theorem replay (n : Nat) :
    Path (run c.seed (c.offset n+512)) (c.start+↑(c.offset n))
      c.delay c.x c.y c.z c.equal c.equal := by
  apply c.launch.path.shift
  intro i hi
  have p := Ruler.same (c.again n) 512 (i-512) (by omega)
  rw [←Ruler.add,frame,frame,show i-512+↑(512:Nat)=i by omega,
    show i-512+↑(c.offset n+512:Nat)=i+↑(c.offset n) by omega] at p
  exact p

theorem locations (n : Nat) :
    (c.old n).right=c.prior.right+↑(c.offset n) ∧
    (c.new n).right=c.now.right+↑(c.offset n) ∧
    (c.old n).left=c.prior.left-↑(c.offset n) ∧
    (c.new n).left=c.now.left-↑(c.offset n) := by
  have p := motion c.prior (c.laps n)
  have h := motion c.now (c.laps n)
  simp only [old,new,offset,Int.natCast_mul,p.1,p.2,h.1,h.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem same_orbit (n : Nat) :
    Holds (run c.seed (c.offset n)) (c.old n) ∧
    Holds (run c.seed (c.offset n+512)) (c.new n) := by
  have p : c.offset n=512*(2*c.laps n) := by unfold offset;omega
  rw [p,Nat.add_comm _ 512,run_add]
  exact ⟨c.initial.always _,c.launch.balances.always _⟩

theorem growth (n : Nat) :
    (c.old n).a=c.a+c.laps n ∧ (c.new n).a=(c.old n).a ∧
    (c.old n).b+1=(c.new n).b ∧ (c.new n).b=c.b+c.laps n ∧
    decide ((c.old n).a=(c.old n).b)=decide (c.gap=1) ∧
    decide ((c.new n).a=(c.new n).b)=c.equal := by
  obtain ⟨l,r,_⟩ := c.prior.together (c.laps n)
  obtain ⟨u,w,_⟩ := c.now.together (c.laps n)
  simp only [old,new,l,r,u,w,Nat.add_right_cancel_iff,c.current_equal,c.previous_equal]
  exact ⟨rfl,rfl,by change c.b-1+c.laps n+1=c.b+c.laps n;unfold b a;omega,rfl,trivial,trivial⟩

end Case
end Rule30.HeadCompare
