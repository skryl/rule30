import Rule30.TrackRideConfiguration

/-! A common five- or 84-tick comparison. Flip just one current
high, run ordinary Rule 30 from that time, and the indicated
generated high is lost. No edit occurs during the main run. -/
namespace Rule30.TrackRide
open DoubleRelay.Bobbin
open TrackBrake (clock depth watch)
open TrackGraft (flip)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def drives (x : Row) (p q : Int) (t : Nat) :=
  x p=true ∧ run x t q=true ∧ run (flip x p) t q=false
def current (d i k : Nat) (a : Bool) := cell d (clock k) i (2+a.toNat)

variable {x : Row} {d i k : Nat} {w : Word} {a b : Bool} {z : Int}

theorem drives_at {x : Row} {t : Nat} {p q : Int}
    (v : run x t p=true) (w : run x (t+84) q=true)
    (e : run (flip (run x t) p) 84 q=false) :
    drives (run x t) p q 84 := by rw [run_add] at w;exact ⟨v,w,e⟩

theorem erased_cell {x : Row} {t : Nat} {p : Int} (v : run x t (p+3)=true) :
    TrackBrake.cut (run x t) p=flip (run x t) (p+3) := by
  funext j
  rw [TrackBrake.cut,TrackGraft.flip]
  split
  · rename_i e;rw [e,v];rfl
  rfl

theorem forward {t h : Nat} (g : TrackBrake.Zone x z t true h)
    (l : clock (k+1)≤t) (v : k+1≤2*h+1) :
    drives (run x (clock k)) (z+3-↑(clock k)) (z+3-↑(clock (k+1))) 84 ∧
    (TrackBrake.phase (k+1)=true →
      drives (run x (clock k)) (z+3-↑(clock k)) (z+39-↑(clock (k+1))) 84) := by
  obtain ⟨a,b,c⟩ := g.intervention l v
  simp only [watch,TrackBrake.record,Prod.mk.injEq,Bool.true_and] at a b c
  have m := a.1
  rw [show z+3-↑(clock k)=z-↑(clock k)+3 by omega] at m
  rw [erased_cell m,show z-↑(clock k)+3=z+3-↑(clock k) by omega] at c
  have u : clock (k+1)=clock k+84 := by unfold clock;omega
  rw [u] at b ⊢
  constructor
  · exact drives_at a.1 b.1 (by rw [show z+3-↑(clock k+84:Nat)=z+3-↑(clock k)-↑(84:Nat) by omega];exact c.1)
  intro q
  rw [q] at b
  exact drives_at a.1 b.2.2 (by
    rw [show z+39-↑(clock k+84:Nat)=z-↑(clock k)+39-↑(84:Nat) by omega];exact c.2.2)

theorem ordinary (e : w[i]?=some a) (l : k≤2*d+2) (q : k+1≤2*depth (d+1+1) i+1) :
    drives (run (row d w) (clock k)) (current d i k a) (current d i (k+1) a) 84 := by
  by_cases f : i=index d
  · subst i
    have h := line d w
    rw [letter,e,Option.getD_some] at h
    obtain ⟨a₀,b₀,c₀⟩ := h.pass (k:=k) (by omega)
    have u (r : Nat) : current d (index d) r a=wire d r (pin a) := by
      rw [current,cell,if_pos rfl,wire];cases a <;> rfl
    rw [u,u]
    rw [show clock (k+1)=clock k+84 by unfold clock;omega] at b₀
    exact drives_at a₀ b₀ c₀
  have r := region e f (r:=2+a.toNat) (by cases a <;> decide)
  rw [show TrackBrake.raw a (2+a.toNat)=true by simp [TrackBrake.raw]] at r
  rw [current,current,cell,cell,if_neg f,if_neg f,if_neg (by unfold clock;omega),
    if_neg (by unfold clock;omega)]
  exact (forward r (k:=k) (by unfold TrackBrake.stop clock;omega) q).1

theorem primary (e : w[0]?=some true) (d : Nat) :
    let k := 2*d+2
    drives (run (row d w) (clock k)) (current d 0 k true) (arm d (clock (k+1)) 23) 84 := by
  have g := region (d:=d) e (by unfold index;exact Nat.ne_of_lt (Nat.two_pow_pos _)) (by decide : 3<12)
  have a : d+1≤depth (d+1+1) 0 := (TrackBrake.layer _ _ _ (by omega)).mpr ⟨0,by rw [Nat.mul_zero]⟩
  rw [show TrackBrake.raw true 3=true by decide] at g
  dsimp only
  rw [current,cell,if_neg (by unfold index;exact Nat.ne_of_lt (Nat.two_pow_pos _)),
    if_neg (by unfold clock;omega)]
  exact (forward g (k:=2*d+2) (by unfold TrackBrake.stop clock;omega)
    (by omega)).2 (by unfold TrackBrake.phase;rw [decide_eq_true (by omega)])

theorem register_drives (h : RightMemory.Ready x z true) (n : Nat) :
    let u := run x (10*n)
    let j := z+↑n
    let v := run u 5
    drives u (j+9) (j+12) 5 ∧ drives u (j+6) (j+5) 5 ∧
    drives v (j+12) (j+9) 5 ∧ drives v (j+5) (j+10) 5 ∧ drives v (j+5) (j+7) 5 ∧
    drives u (j+1) (j+5) 5 ∧ drives u (j+6) (j+10) 5 ∧
    drives v (j+10) (j+9) 5 ∧ drives v (j+10) (j+10) 5 ∧ drives v (j+10) (j+7) 5 := by
  have r := h.travel n
  obtain ⟨a,b,_,c,e,f,g,i,k,l⟩ := sustained r
  obtain ⟨m,o,p,q,s,t,u⟩ := causal_flag r
  obtain ⟨a',b',c',_⟩ := sustained r.next
  rw [show 10=5+5 by decide,run_add _ 5 5] at a' b' c'
  rw [show z+↑n+1+9=z+↑n+10 by omega] at a'
  rw [show z+↑n+1+6=z+↑n+7 by omega] at b'
  rw [show z+↑n+1+8=z+↑n+9 by omega] at c'
  exact ⟨⟨a,c,f⟩,⟨b,e,g⟩,⟨c,c',i⟩,⟨e,a',k⟩,⟨e,b',l⟩,
      ⟨m,e,p⟩,⟨b,o,q⟩,⟨o,c',s⟩,⟨o,a',t⟩,⟨o,b',u⟩⟩

end Rule30.TrackRide
