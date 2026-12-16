import Rule30.ForwardLoomBobbinDeadlineResult

/-! Two cubic timers can arrive in either order. When the right clock
arrives first, the left clock has already advanced one extra sweep.
Translation of the write position handles precisely that odd step. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Meet
open Deadline

def shift (x : State) := State.mk (x.write+4) (x.ones.map fun d => d+4)

theorem moved (q : Digit) (u : Tape) : send (q+4) u=shift (send q u) := by
  induction u generalizing q with
  | nil => rfl
  | cons r u ih =>
    have h : ∀p d : Digit,Fifo.next (p+4) d=Fifo.next p d+4 ∧
        put (p+4) d=(put p d).map fun i => i+4 := by decide
    rw [send.cons,send.cons,(h q r).1,(h q r).2,ih]
    simp [shift,pre,List.map_append]

def Live (u : Tape) := (send 4 u).write=4 ∧ Depth.Open (send 4 u).ones

theorem live_after {u v : Tape} (g : send 0 u=⟨0,v⟩) (a : noFour v) (b : v≠[]) :
    Live u := by
  rw [Live,show (4:Digit)=0+4 from rfl,moved,g]
  refine ⟨rfl,?_,?_⟩
  · simpa [shift] using b
  intro r h
  obtain ⟨x,c,e⟩ := List.mem_map.mp h
  have d : ∀x : Digit,x≠4 → x+4≠3 := by decide
  rw [←e]
  exact d x (a x c)

theorem active (i t : Nat) (h : t<i) :
    ∃u,Runs (2*t) (Cubic.release i 4) u ∧ (send 0 u).write=0 ∧
      (send 4 u).write=4 ∧ Live (send 0 u).ones ∧ Live (send 4 u).ones := by
  obtain ⟨u,g,p⟩ := waiting i 4 (by decide) t h
  have next : ∃v,Runs (2*(t+1)) (Cubic.release i 4) v ∧ noFour v ∧ v≠[] := by
    by_cases e : t+1=i
    · rw [e]
      exact ⟨_,Cubic.releaseAt _ _,by unfold noFour;decide,by decide⟩
    obtain ⟨v,k,l⟩ := waiting i 4 (by decide) (t+1) (by omega)
    refine ⟨v,k,l.1.flat.old,?_⟩
    intro a
    exact l.2 (by rw [a];rfl)
  obtain ⟨v,a,b,c⟩ := next
  have e := a.done
  rw [Nat.mul_succ,turns.add,g.done] at e
  change send (send 0 u).write (send 0 u).ones=⟨0,v⟩ at e
  rw [p.1.flat.write] at e
  exact ⟨u,g,p.1.flat.write,p.1.clear.write,live_after e b c,
    Depth.step _ ⟨p.2,p.1.clear.safe⟩⟩

def clocks (i j : Nat) := Cubic.release i 4 ++ Cubic.release j 4
def together := Cubic.pulse 4 ++ Cubic.pulse 4

theorem matched (i : Nat) : Runs (2*i) (clocks i i) together :=
  (Cubic.releaseAt _ _).append (Cubic.releaseAt _ _)

theorem apart (i j : Nat) (d : i≠j) :
    ∃u z,Runs (2*min i j) (clocks i j) u ∧ send 0 u=⟨4,z⟩ ∧ Live z := by
  have pulse : send 0 (Cubic.pulse 4)=⟨4,[]⟩ := rfl
  by_cases h : i<j
  · obtain ⟨v,g,_,b,_,r⟩ := active j i h
    rw [Nat.min_eq_left (by omega)]
    refine ⟨_,_,(Cubic.releaseAt i 4).append g,?_,r⟩
    rw [send.append,pulse,pre.nil]
    exact congrArg (fun q => State.mk q (send 4 v).ones) b
  obtain ⟨v,g,a,_,r,_⟩ := active i j (by omega)
  rw [Nat.min_eq_right (by omega)]
  refine ⟨_,_,g.append (Cubic.releaseAt j 4),?_,r⟩
  rw [send.append,a,pulse]
  simp [pre]

/-- Any low target survives the wait without an allocated gate bound. -/
theorem holds {u : Tape} (h : Soft u) (n : Nat) : Runs (2*n) u u := by
  have a : Cubic.Low u := by
    induction u with
    | nil => exact Cubic.low_nil
    | cons r u ih =>
      exact (Cubic.low_single r (h _ List.mem_cons_self)).join
        (ih fun d m => h d (List.mem_cons_of_mem r m))
  exact a.keep _

def plan (i j : Nat) (u : Tape) := clocks i j ++ u

theorem dispatch (i j : Nat) (u : Tape) (h : Soft u) :
    ∃z,turns ⟨0,plan i j u⟩ (2*min i j+1)=pre z (send (if i=j then 3 else 4) u) ∧
      (i=j → z=[]) ∧ (i≠j → Live z) := by
  by_cases d : i=j
  · subst j
    refine ⟨[],?_,fun _ => rfl,by simp⟩
    rw [Nat.min_self,turns,plan,((matched i).append (holds h i)).done,turn,send.append,
      if_pos rfl]
    rfl
  obtain ⟨v,z,a,b,c⟩ := apart i j d
  refine ⟨z,?_,fun e => False.elim (d e),fun _ => c⟩
  rw [turns,plan,(a.append (holds h _)).done,turn,send.append,b,if_neg d]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Meet
