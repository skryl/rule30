import Rule30.WatchHeadScaleDecision

/-!
The high bank returns after every command. Extending this return
down to the first receiver costs finitely many period doublings.
The four amounts keep increasing between the resulting meetings.
-/
namespace Rule30.HeadScale.Input
open Ruler (frame)
open HeadRates (shift tick)

variable (c : Input)

def span := 27+c.width
def growth (n : Nat) := n*2^c.span
def offset (n : Nat) := tick (8*c.growth n)
def scene (n : Nat) := frame c.seed (c.offset n)

theorem advances (n : Nat) : n≤c.growth n :=
  Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)

theorem physical (n t : Nat) (i : Int) :
    run (c.scene n) t i=run c.seed (c.offset n+t) (i+↑(c.offset n)) := by
  have f := congrFun (Ruler.add c.seed (c.offset n) t) (i-↑t)
  rw [frame,frame,show i-↑t+↑(c.offset n+t:Nat)=i+↑(c.offset n) by omega,
    Int.sub_add_cancel] at f
  exact f.symm

theorem high_return (j : Int) (hi : ↑(start c.u)≤j) :
    frame c.seed 736 j=c.seed j := by
  have a := (c.running 1).high (j-↑(start c.u)) (by omega)
  have b := c.initial.high (j-↑(start c.u)) (by omega)
  have e := a.trans b.symm
  rw [shift,shift,seat,seat,show c.state.a 2=c.u from rfl,tick,tick,
    show j-↑(start c.u)+↑(start c.u+736*1:Nat)=j+↑(736:Nat) by omega,
    show j-↑(start c.u)+↑(start c.u+736*0:Nat)=j by omega] at e
  exact e

private theorem period (s : Nat) (i : Int) (l : c.floor≤i) :
    frame c.seed (s+736*2^c.span) i=frame c.seed s i := by
  let j : Int := ↑(start c.u)-1
  have u (k : Int) (hk : k<0) :
      Cascade.frame c.seed j (0+736) k=Cascade.frame c.seed j 0 k := by
    rw [Cascade.frame,Cascade.frame,show j+↑(0+736:Nat)-k=j-k+↑(736:Nat) by omega,
      show j+↑(0:Nat)-k=j-k by omega]
    exact c.high_return _ (by unfold j;omega)
  have t : j-i<↑c.span := by unfold j span;unfold floor base at l;omega
  have a := Cascade.repeat_from_tail c.seed j 0 736 u c.span s _ t
  rw [Cascade.frame,Cascade.frame,Nat.zero_add,show j+↑(s+736*2^c.span:Nat)-(j-i)=
    i+↑(s+736*2^c.span:Nat) by omega,show j+↑s-(j-i)=i+↑s by omega] at a
  exact a

theorem returns (n : Nat) (i : Int) (l : c.floor≤i) : c.scene n i=c.seed i := by
  have all (m : Nat) : frame c.seed (m*(736*2^c.span)) i=c.seed i := by
    induction m with
    | zero => rw [Nat.zero_mul,Ruler.origin]
    | succ m ih => rw [Nat.succ_mul,c.period _ i l,ih]
  have h : c.offset n=8*n*(736*2^c.span) := by
    simp only [offset,tick,growth,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [scene,h]
  exact all _

theorem replay (n : Nat) : Channel (run (c.scene n) 1473) c c.near := by
  have p := c.geometry
  have eq (i : Int) (h : c.marker-17≤i) : run (c.scene n) 1473 i=run c.seed 1473 i :=
    light_cone (fun j l _ => c.returns n j (by omega))
  obtain ⟨i,b,d⟩ := c.launch.beacon
  constructor
  · intro j hj;rw [eq _ (by omega),c.launch.packet _ hj]
  · intro j lo hi;rw [eq _ (by omega),c.launch.gap _ lo hi]
  · rw [eq _ (by omega),c.launch.source]
  exact ⟨i,b,by rw [eq _ (by omega),d]⟩

end Rule30.HeadScale.Input
