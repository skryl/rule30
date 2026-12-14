import Rule30.WatchHeadCascadeRun

/-!
At translated repetitions the upper balances are larger and still
get their physical update. The second pair starts with its original
values. These are returns of a finite suffix on the same orbit.
-/
namespace Rule30.HeadCascade.Input
open Ruler (frame)
open HeadBalances (Form Holds)

variable (c : Input)

def span := (c.edge+23-c.bottom).toNat
def growth (n : Nat) := n*HeadBoundary.power c.span
def offset (n : Nat) := 1024*c.growth n
def scene (n : Nat) := frame c.seed (c.offset n)

theorem increases (n : Nat) : n≤c.growth n :=
  Nat.le_mul_of_pos_right n (Nat.mul_pos (by decide) (Nat.two_pow_pos _))

theorem physical (n t : Nat) (i : Int) :
    run (c.scene n) t i=run c.seed (c.offset n+t) (i+↑(c.offset n)) := by
  have f := congrFun (Ruler.add c.seed (c.offset n) t) (i-↑t)
  rw [frame,frame,show i-↑t+↑(c.offset n+t:Nat)=i+↑(c.offset n) by omega,
    Int.sub_add_cancel] at f
  exact f.symm

private theorem repeat_at (m : Nat) (i : Int) (lo : c.bottom-512≤i) :
    frame c.seed (m*HeadBoundary.power c.span) i=c.seed i := by
  induction m with
  | zero => rw [Nat.zero_mul,Ruler.origin]
  | succ m ih =>
    have p := c.positions
    have h (k : Int) (l : c.bottom-512+↑c.span≤k) : c.seed k=false :=
      (Form.right c.initial).2 k (by unfold span at l;omega)
    rw [Nat.succ_mul,frame,HeadBoundary.returns c.span h _ _ lo]
    exact ih

theorem returns (n : Nat) (i : Int) (lo : c.bottom-512≤i) :
    c.scene n i=c.seed i := by
  rw [scene,offset,growth,←Nat.mul_assoc]
  exact c.repeat_at _ i lo

theorem replay (n : Nat) :
    Opened (run (c.scene n) c.beginTime) 1024 c.u c.d c.x c.k c.first := by
  have eq (i : Int) (lo : c.bottom≤i) : run (c.scene n) 512 i=run c.seed 512 i :=
    light_cone (fun j l _ => c.returns n j (by omega))
  have p := c.positions
  rw [beginTime,run_add]
  apply c.pass
  · constructor
    · intro i hi
      rw [eq _ (by omega),c.sending.start i hi]
    intro i l g
    rw [eq _ (by omega)]
    exact c.sending.blank i l g
  · rw [eq _ (by unfold corner;omega)]
    exact c.address
  intro i hi
  unfold width at hi
  rw [eq _ (by omega),c.preload i hi]

theorem full (n : Nat) :
    let m := c.growth n
    let a := c.counts.prior.iterate (2*m)
    let b := c.counts.now.iterate (2*m)
    Holds (run c.seed (c.offset n)) a ∧ Holds (run c.seed (c.offset n+512)) b ∧
    b.a=a.a ∧ b.b=a.b+1 ∧ b.a=c.counts.a+m ∧ b.b=c.counts.b+m ∧
    decide (a.a=a.b)=decide (c.gap=1) ∧
    Opened (run (c.scene n) c.beginTime) 1024 c.u c.d c.x c.k (decide (b.a=b.b)) := by
  have p : c.offset n=512*(2*c.growth n) := by unfold offset;omega
  have l : Holds (run c.seed (c.offset n)) (c.counts.prior.iterate (2*c.growth n)) := by
    rw [p];exact c.initial.always _
  have g : Holds (run c.seed (c.offset n+512)) (c.counts.now.iterate (2*c.growth n)) := by
    rw [Nat.add_comm _ 512,run_add,p];exact c.active.always _
  dsimp only
  refine ⟨l,g,?_⟩
  obtain ⟨u,d,_⟩ := c.counts.prior.together (c.growth n)
  obtain ⟨x,y,_⟩ := c.counts.now.together (c.growth n)
  simp only [u,d,x,y,Nat.add_right_cancel_iff,c.counts.current_equal,c.counts.previous_equal]
  refine ⟨rfl,?_,rfl,rfl,rfl,c.replay n⟩
  change c.counts.b+c.growth n=c.counts.b-1+c.growth n+1
  have t := c.dimensions
  omega

end Rule30.HeadCascade.Input
