import Rule30.WatchHeadRenewGrowth

/-!
All the lower comparisons repeat, with the same prepared gap but
without replacing the amounts. The upper machine runs throughout.
Both numbers increase between consecutive comparisons. At the
physical instant of every decision the answer agrees with equality
of the two larger amounts at the corresponding launch.
-/
namespace Rule30.HeadRenew.Input
open Ruler (frame)
open HeadCompare (writeX)
open HeadCascade (Written)
open HeadBalances (Counts)

variable (c : Input)

def span := (c.source+1-c.bottom).toNat
def growth (n : Nat) := n*HeadBoundary.power c.span
def offset (n : Nat) := 32*c.growth n
def scene (n : Nat) := frame c.seed (c.offset n)

theorem increases (n : Nat) : n≤c.growth n :=
  Nat.le_mul_of_pos_right n (Nat.mul_pos (by decide) (Nat.two_pow_pos _))

theorem physical (n t : Nat) (i : Int) :
    run (c.scene n) t i=run c.seed (c.offset n+t) (i+↑(c.offset n)) := by
  have f := congrFun (Ruler.add c.seed (c.offset n) t) (i-↑t)
  rw [frame,frame,show i-↑t+↑(c.offset n+t:Nat)=i+↑(c.offset n) by omega,
    Int.sub_add_cancel] at f
  exact f.symm

private theorem repeat_at (m : Nat) (i : Int) (lo : c.bottom≤i) :
    frame c.seed (m*HeadBoundary.power c.span) i=c.seed i := by
  induction m with
  | zero => rw [Nat.zero_mul,Ruler.origin]
  | succ m ih =>
    have h (k : Int) (l : c.bottom+↑c.span≤k) : c.seed k=false :=
      c.initial.extreme.2 k (by rw [(c.positions _).2.1];unfold span at l;omega)
    rw [Nat.succ_mul,frame,HeadBoundary.returns c.span h _ _ lo]
    exact ih

theorem returns (n : Nat) (i : Int) (lo : c.bottom≤i) :
    c.scene n i=c.seed i := by
  rw [scene,offset,growth,←Nat.mul_assoc]
  exact c.repeat_at _ i lo

theorem replay (n : Nat) : c.Ready (run (c.scene n) 8) c.q c.q (!c.q) := by
  have eq (t : Nat) (i : Int) (lo : c.bottom+t≤i) :
      run (c.scene n) t i=run c.seed t i :=
    light_cone (fun j l _ => c.returns n j (by omega))
  have p := c.space
  constructor
  · intro i
    rw [eq 8 _ (by unfold bottom;omega)]
    exact c.stored _
  change HeadCascade.Meter (run (c.scene n) 9) 0 c.u c.d c.k
  refine ⟨c.ordered,?_,?_⟩
  · intro i hi
    rw [eq 9 _ (by unfold bottom marker;omega)]
    exact c.armed.packet i hi
  intro i l g
  rw [eq 9 _ (by unfold bottom marker;omega)]
  exact c.armed.gap i l g

theorem writes (n : Nat) :
    let a := c.answer c.q
    let t := c.offset n
    run c.seed (t+8+(1+c.time)) t=(!a) ∧
    Written (run c.seed (t+c.finish)) (-7+↑t) (writeX c.k a) a := by
  have r := c.replay n
  have y := r.control.read.2
  have z := r.write
  dsimp only at z ⊢
  rw [←run_add,show (-17:Int)+17=0 by decide,c.physical,Int.zero_add,
    ←Nat.add_assoc,(c.result _).1] at y
  rw [←run_add,(c.result _).1] at z
  refine ⟨y,⟨?_,?_⟩⟩
  · obtain ⟨a,b,d⟩ := z.fields
    rw [c.physical] at a b d
    exact ⟨by rw [show -7+↑(c.offset n)+1=(-7+1)+↑(c.offset n) by omega];exact a,
      by rw [show -7+↑(c.offset n)+2=(-7+2)+↑(c.offset n) by omega];exact b,d⟩
  have g := z.guard
  rw [c.physical] at g
  rw [show -7+↑(c.offset n)+3=(-7+3)+↑(c.offset n) by omega]
  exact g

theorem full (n : Nat) :
    let t := c.offset n
    let s := (c.counts c.q).iterate (2*(2*c.growth n))
    let a := decide (s.next.a=s.next.b)
    Holds (run c.seed t) s ∧ Holds (run c.seed (t+8)) s.next ∧
    s.a=(c.counts c.q).a+2*c.growth n ∧ s.b=(c.counts c.q).b+2*c.growth n ∧
    s.a≠s.b ∧ s.q=c.q ∧ a=c.answer c.q ∧
    run c.seed (t+8+(1+c.time)) t=(!a) ∧
    Written (run c.seed (t+c.finish)) (-7+↑t) (writeX c.k a) a := by
  have p : c.offset n=8*(2*(2*c.growth n)) := by unfold offset;omega
  have l := c.initial.always (2*(2*c.growth n))
  rw [←p] at l
  obtain ⟨x,y,q,_⟩ := (c.counts c.q).together (2*c.growth n)
  dsimp only
  refine ⟨l,by rw [run_add];exact l.step,x,y,?_,q,?_⟩
  · rw [x,y]
    have f := c.old c.q
    omega
  have e : let s := (c.counts c.q).iterate (2*(2*c.growth n))
           decide (s.next.a=s.next.b)=c.answer c.q := by
    simp only [Counts.next,x,y,q,answer]
    simp only [Nat.add_right_comm _ (2*c.growth n) _,Nat.add_right_cancel_iff]
  dsimp only at e
  rw [e]
  exact ⟨rfl,c.writes n⟩

end Rule30.HeadRenew.Input
