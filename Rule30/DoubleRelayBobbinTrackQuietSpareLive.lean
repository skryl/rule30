import Rule30.DoubleRelayBobbinTrackQuietSpareReturn

/-! Two single-cell registers approaching one another. The spare
at distance one behind the left-moving register is kept high.
This makes equality insensitive to either register's edit history. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

structure Live (x : Row) (m n i : Nat) (b u : Bool) : Prop extends Current x m n i b where
  mark : x (against m n i)=u
  next : x (against m n i+1)=true
  tail : ∃(z : Row) (r : Int),∀j>r,x j=run z (2*i) j

variable {m n i : Nat} {x : Row} {b u : Bool}

theorem Live.start (m n : Nat) (b u w : Bool) (z : Row) :
    Live (device m n b u true w z) m n 0 b u := by
  have e : ray m n 0=entry m n := by simp [ray]
  have a : against m n 0=place m n := by simp [against]
  have d : entry m n+2<place m n := by unfold place distance;omega
  have h (j : Int) (l : entry m n≤j) : device m n b u true w z j=strip m n b u true w z j :=
    if_neg (by omega)
  have c := valid m n b u true w z
  have v := values m n b u true w z
  refine ⟨⟨Nat.zero_le _,?_,?_⟩,?_,?_,⟨device m n b u true w z,0,fun j _ => rfl⟩⟩
  · rw [e,Nat.sub_zero]
    exact ⟨(h _ (by omega)).trans c.lower,(h _ (by omega)).trans c.neighbor,
      (h _ (by omega)).trans c.data,fun j l q => (h _ (by omega)).trans (c.blank _ l q)⟩
  · intro j p
    simp only [atRay,Nat.mul_zero,run,Int.natCast_zero,Int.add_zero,e]
    exact if_pos (by omega)
  · rw [a,h _ (by omega),v.1]
  rw [a,h _ (by omega),v.2.1]

theorem near (p : i≤m) : ray m n i+↑(distance (m-i))=against m n i := by
  unfold ray distance against place distance
  omega

theorem Live.wait (h : Live x m n i b u) (l : i<m) :
    Live (run x 2) m n (i+1) b u := by
  have a := h.bound
  have e := near (n:=n) a
  have g (j : Int) (l : ray m n i+2<j) (d : j<against m n i) : x j=false :=
    h.upper.blank _ l (by omega)
  have ed : ray m n i+9<against m n i := by unfold distance at e;omega
  have p : ray m n (i+1)=ray m n i+2 := by unfold ray;omega
  have q : against m n (i+1)=against m n i-2 := by unfold against;omega
  have r (j : Int) (l : ray m n i+3<j) (d : j<against m n i-1) : run x 1 j=false := by
    change localRule (x (j-1)) (x j) (x (j+1))=false
    rw [g _ (by omega) (by omega),g _ (by omega) (by omega),g _ (by omega) (by omega)]
    rfl
  have f : run x 1 (against m n i-1)=u := by
    change localRule (x _) (x _) (x _)=_
    rw [Int.sub_add_cancel,h.mark,g _ (by omega) (by omega),g _ (by omega) (by omega)]
    simp [localRule]
  have w : run x 1 (against m n i)=true := by
    change localRule (x _) (x _) (x _)=_
    rw [h.next,g _ (by omega) (by omega)]
    simp [localRule]
  refine ⟨⟨by omega,?_,?_⟩,?_,?_,?_⟩
  · have d := h.upper.even 1 (by omega)
    rw [decide_eq_false (show 1≠m-i+1 by omega)] at d
    simp only [atRay,show 2*1=2 from rfl,Int.add_zero,Bool.false_and,Bool.xor_false] at d
    rw [p]
    refine ⟨d.1,d.2.1,d.2.2,?_⟩
    intro j t z
    have k := near (n:=n) (show i+1≤m by omega)
    rw [run,Rule30.step,r _ (by omega) (by omega),r _ (by omega) (by omega),
      r _ (by omega) (by omega)]
    rfl
  · intro j t
    have d := h.lower 2 (by unfold duration;omega) j t
    rw [atRay,show 2*i+2=2*(i+1) by omega] at d
    rwa [p]
  · rw [q,run,Rule30.step,show against m n i-2+1=against m n i-1 by omega,
      f,r _ (by omega) (by omega),r _ (by omega) (by omega)]
    simp [localRule]
  · rw [q,show against m n i-2+1=against m n i-1 by omega,run,Rule30.step,
      Int.sub_add_cancel,w,r _ (by omega) (by omega)]
    simp [localRule]
  obtain ⟨y,j,d⟩ := h.tail
  refine ⟨y,j+2,fun c k => ?_⟩
  rw [show 2*(i+1)=2*i+2 by omega,run_add]
  exact light_cone (fun v l _ => d _ (by omega))

def toggle (m n i : Nat) (x : Row) (p : Bool × Bool) : Row := fun j =>
  if j=ray m n i+2 then x j ^^ p.1 else if j=against m n i then x j ^^ p.2 else x j

theorem Live.edit (h : Live x m n i b u) (p : Bool × Bool) :
    Live (toggle m n i x p) m n i (b ^^ p.1) (u ^^ p.2) := by
  have g := near (n:=n) h.bound
  have d : ray m n i+2<against m n i := by unfold distance at g;omega
  refine ⟨⟨h.bound,⟨?_,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩
  · rw [toggle,if_neg (by omega),if_neg (by omega),h.upper.lower]
  · rw [toggle,if_neg (by omega),if_neg (by omega),h.upper.neighbor]
  · rw [toggle,if_pos rfl,h.upper.data]
  · intro j l r
    rw [toggle,if_neg (by omega),if_neg (by omega),h.upper.blank _ l r]
  · intro j t
    rw [toggle,if_neg (by omega),if_neg (by omega),h.west j t]
  · rw [toggle,if_neg (by omega),if_pos rfl,h.mark]
  · rw [toggle,if_neg (by omega),if_neg (by omega),h.next]
  obtain ⟨y,k,a⟩ := h.tail
  exact ⟨y,max k (against m n i),fun j g =>
    by rw [toggle,if_neg (by omega),if_neg (by omega),a _ (by omega)]⟩

theorem Live.receiver (h : Live x m n i b u) :
    (∃s,Welcome.five (link i x) s) ↔ b=u := by
  obtain ⟨z,j,d⟩ := h.tail
  rw [h.toCurrent.receiver d,pulse,near h.bound,h.mark,h.next,vote]
  cases b <;> cases u <;> simp

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
