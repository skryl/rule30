import Rule30.CompassQueueFlareMillTime

/-!
Trigger one copy of a fixed orbit after any number of rotations.
Both temporal tests include the seam. In particular, the trigger
can be issued after the full source queue has been regenerated.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
set_option Elab.async false

def splice (f g : Nat → Bool) (s t : Nat) := if t<s then f t else g (t-s)
def seen (n i r : Nat) (a : Int) :=
  splice (trace (idle n) a) (trace (trigger n i r) a) (572*r)

variable {n i j r t p k : Nat} {a : Int} {f g : Nat → Bool}

private theorem afterTriple (u : 2≤t) (k : Nat) :
    triple (splice f g k) (k+t) ↔ triple g t := by
  simp only [triple,splice,if_neg (show ¬k+t-2<k by omega),
    if_neg (show ¬k+t-1<k by omega),if_neg (show ¬k+t<k by omega),
    show k+t-2-k=t-2 by omega,show k+t-1-k=t-1 by omega,Nat.add_sub_cancel_left]
  simp [u,show 2≤k+t by omega]

private theorem afterDouble (u : 1≤t) (k : Nat) :
    double (splice f g k) (k+t) ↔ double g t := by
  simp only [double,splice,if_neg (show ¬k+t-1<k by omega),if_neg (show ¬k+t<k by omega),
    show k+t-1-k=t-1 by omega,Nat.add_sub_cancel_left]
  simp [u,show 1≤k+t by omega]

theorem First.shiftTriple (h : First (triple g) t) (q : ∀ u,¬triple f u)
    (l : ∀ j<2,g j=f (k+j)) : First (triple (splice f g k)) (k+t) := by
  refine ⟨(afterTriple h.1.1 k).mpr h.1,?_⟩
  intro u a b
  by_cases c : k+2≤u
  · rw [show u=k+(u-k) by omega,afterTriple (by omega)] at b
    exact h.2 _ (by omega) b
  have e (j : Nat) (v : j≤u) : splice f g k j=f j := by
    rw [splice];split
    · rfl
    rw [l _ (by omega),Nat.add_sub_of_le (by omega)]
  unfold triple at b
  rw [e _ (by omega),e _ (by omega),e _ (by omega)] at b
  exact q _ b

theorem First.shiftDouble (h : First (double g) t) (q : ∀ u,¬double f u)
    (l : ∀ j<2,g j=f (k+j)) : First (double (splice f g k)) (k+t) := by
  refine ⟨(afterDouble h.1.1 k).mpr h.1,?_⟩
  intro u a b
  by_cases c : k+1≤u
  · rw [show u=k+(u-k) by omega,afterDouble (by omega)] at b
    exact h.2 _ (by omega) b
  have e (j : Nat) (v : j≤u) : splice f g k j=f j := by
    rw [splice];split
    · rfl
    rw [l _ (by omega),Nat.add_sub_of_le (by omega)]
  unfold double at b
  rw [e _ (by omega),e _ (by omega)] at b
  exact q _ b

private theorem prior (n i r : Nat) (b : a+1<slot n i) (t : Nat) (l : t<2) :
    trace (trigger n i r) a t=trace (idle n) a (572*r+t) := by
  rw [trace,trace,run_add,trigger,wait]
  rcases show t=0 ∨ t=1 by omega with rfl|rfl
  · rw [run,run,Copy.flip,if_neg (by omega)]
  rw [run,run,run,run,Rule30.step,Rule30.step,Copy.flip,Copy.flip,Copy.flip,
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem stations (r : Nat) (h : i≤n) (l : p≤last n i) :
    First (triple (seen n i r (pin p))) (572*r+pinAt (last n i-p)) ∧
    First (double (seen n i r (clock p))) (572*r+event (last n i-p)) := by
  have a : p≤last n n := by unfold last at *;omega
  have s : Station (trigger n i r) (last n i) := ready r h
  obtain ⟨v,b⟩ := s.columns l
  refine ⟨v.shiftTriple (fun _ => noPin n _ a) (prior _ _ _ ?_),
          b.shiftDouble (fun _ => noPair n _ a) (prior _ _ _ ?_)⟩ <;>
      simp only [pin,clock,slot,point,base] <;> omega

theorem witness (r : Nat) (h : i≤n) :
    let k := i+1+(n+1)
    let a := last n 0
    let b := a-(n+2)
    First (double (seen n i r (clock a))) (stamp (5*r+head i)) ∧
    First (double (seen n i r (clock b))) (stamp (5*r+head k)) ∧
    First (double (seen n i r 2)) (stamp (5*r+finish n i)) := by
  have v := (stations r h (p:=last n 0) (by unfold last;omega)).2
  have w := (stations r h (p:=last n 0-(n+2)) (by unfold last;omega)).2
  have e := (stations r h (p:=0) (Nat.zero_le _)).2
  have addStamp (q : Nat) : stamp (5*r+q)=572*r+stamp q := by
    rw [stamp,stamp,show (5*r+q)/5=r+q/5 by omega,show (5*r+q)%5=q%5 by omega]
    omega
  rw [show last n i-last n 0=i by unfold last;omega] at v
  rw [show last n i-(last n 0-(n+2))=i+1+(n+1) by unfold last;omega] at w
  dsimp only
  rw [addStamp,addStamp,addStamp,command,command,sync]
  exact ⟨v,w,e⟩

theorem unbounded (h : i≤n) (l : n+2≤r) :
    let w := live n
    let q := change (state w (5*r)) i
    let fresh := (writes w (5*r)).drop (5*r-w.length)
    fresh[index i]?=some false ∧ wait n r (slot n i)=false ∧
    trigger n i r (slot n i)=true ∧
    (∀ a,trigger n i r a≠wait n r a ↔ a=slot n i) ∧
    (∀ t,¬double (trace (idle n) 2) t) ∧
    (∀ t<finish n i,¬CTS.halted (iterateSource CTS.next q t)) ∧
    CTS.halted (iterateSource CTS.next q (finish n i)) ∧
    First (double (seen n i r 2)) (stamp (5*r+finish n i)) := by
  dsimp only
  rw [(refreshed h l).2.2]
  exact ⟨(refreshed h l).2.1,low r h,high r h,switched n i r,
    fun _ => noPair n _ (p:=0) (by omega),(exhaustion h).2,(exhaustion h).1,(witness r h).2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
