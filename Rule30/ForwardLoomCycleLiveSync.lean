import Rule30.ForwardLoomCycleLivePeriod

/-! The 54 backward steps in a frame meet 54 explicit 010
synchronizers. They absorb any choices at the boundary. -/
namespace Rule30.ForwardLoom.Cycle.Live
open Watched.Control (Rail shove Pair push pairs)

def spacing : List Nat :=
  [20,29,38,42,46,71,77,84,92,98,102,109,123,130,136,142,155,161,
   166,197,223,234,250,257,269,280,299,304,310,318,334,339,371,
   393,406,412,416,427,466,484,521,532,543,553,567,574,583,
   604,608,618,630,637,641,651,655]
def offset (k : Nat) := spacing[k]?.getD 0

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem anchors (k : Nat) (h : k<54) :
    20≤offset k ∧ offset k+4≤offset (k+1) ∧
    ground (54-k) (offset k)=false ∧
    ground (54-k) (offset k+1)=true ∧
    ground (54-k) (offset k+2)=false := by
  have r : ∀j : Fin 54,20≤offset j.val ∧ offset j.val+4≤offset (j.val+1) ∧
      ground (54-j.val) (offset j.val)=false ∧
      ground (54-j.val) (offset j.val+1)=true ∧
      ground (54-j.val) (offset j.val+2)=false := by decide +kernel
  exact r ⟨k,h⟩

private theorem lock (v : Bool) (a b : Pair) :
    push v (push false (push true (push false a)))=
    push v (push false (push true (push false b))) := by
  obtain ⟨x,y⟩ := a
  obtain ⟨w,z⟩ := b
  cases x <;> cases y <;> cases w <;> cases z <;> rfl

theorem sync {u : Rail} {a t : Nat} (f : ∀i≥a,u i=ground (t+1) i)
    (m : ground (t+1) a=false) (n : ground (t+1) (a+1)=true)
    (l : ground (t+1) (a+2)=false) (c : Bool) (j : Nat) (h : a+4≤j) :
    shove u c j=ground t j := by
  obtain ⟨k,rfl⟩ : ∃k,j=a+4+k := ⟨j-(a+4),by omega⟩
  clear h
  change (Watched.Control.pairs u (c,false) _).1=(field t _).1
  apply congrArg Prod.fst
  induction k with
  | zero =>
    rw [Nat.add_zero,Watched.Control.pairs,Watched.Control.pairs,Watched.Control.pairs,Watched.Control.pairs,backward t (a+3),
      backward t (a+2),backward t (a+1),backward t a,
      f (a+3) (by omega),f (a+2) (by omega),f (a+1) (by omega),f a (by omega),l,n,m]
    exact lock _ _ _
  | succ k ih =>
    rw [Nat.add_succ (a+4) k,Watched.Control.pairs,backward,ih,f _ (by omega)]

def Tail (s k : Nat) (u : Rail) :=
  ∀i≥offset k+8370*s,u i=ground (54-k) i

theorem Tail.more {u : Rail} {s k : Nat} (g : Tail s k u)
    (l : k<54) (c : Bool) : Tail s (k+1) (shove u c) := by
  obtain ⟨a,e,v,w,m⟩ := anchors k l
  have n : 54-k=54-(k+1)+1 := by omega
  let b := offset k+8370*s
  intro i h
  apply sync (a:=b)
  · rw [←n];exact g
  · rw [←n,around _ _ _ a,v]
  · rw [←n,show b+1=offset k+1+8370*s by unfold b;omega,
      around _ _ _ (by omega),w]
  · rw [←n,show b+2=offset k+2+8370*s by unfold b;omega,
      around _ _ _ (by omega),m]
  unfold b;omega

end Rule30.ForwardLoom.Cycle.Live
