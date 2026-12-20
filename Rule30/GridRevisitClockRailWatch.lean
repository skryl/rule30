import Rule30.GridRevisitClockRailField

/-!
A physical receiver with arbitrary eastern continuation. The receiver
assumes an ordinary primed front on a homogeneous tail at a launch
time d. Its fixed detector needs neither d nor the incoming count.
-/
namespace Rule30.Grid.Revisit.ClockRail
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

def snapshot (y : Row) (j : Nat) : Tape := fun r => y (↑j-↑r)
def First (y : Row) (t : Nat) :=
  detector.fires (Rule30.run y t) ∧ ∀r,r<t → ¬detector.fires (Rule30.run y r)

theorem view (y : Row) (j t i : Nat) (l : 2*t≤i) :
    steps (snapshot y j) t i=Rule30.run y t (↑j+↑t-↑i) := by
  induction t generalizing i with
  | zero => rw [Int.natCast_zero,Int.add_zero];rfl
  | succ t ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    rw [Nat.add_comm 2,steps,push,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      Rule30.run,step,localRule,
      show ↑j+↑(t+1:Nat)-↑(r+2:Nat)-1=↑j+↑t-(↑(r+2:Nat):Int) by omega,
      show ↑j+↑(t+1:Nat)-↑(r+2:Nat)+1=↑j+↑t-(↑r:Int) by omega,
      show ↑j+↑(t+1:Nat)-↑(r+2:Nat)=↑j+↑t-(↑(r+1:Nat):Int) by omega]

theorem inspect (y : Row) (j t : Nat) (l : t≤j) :
    detector.fires (Rule30.run y t) ↔ Mark (steps (snapshot y j) t) (j+t) := by
  have e (u : Nat) : steps (snapshot y j) t (j+t+u)=Rule30.run y t (-↑u) := by
    rw [view _ _ _ _ (by omega),show ↑j+↑t-↑(j+t+u:Nat)= -(↑u:Int) by omega]
  simp only [fires,Mark,e]

structure Launch (y : Row) (s n d i : Nat) (b : Bool) : Prop where
  openEast : ∀r, Post (steps (snapshot y (s+r)) d) (r+n) i b
  cold : ∃p,∀r, drop (snapshot y (s+r)) (r+n)=idle p

variable {y : Row} {s n d i k : Nat} {b : Bool}

theorem Launch.first (h : Launch y s n d i b) (l : n+d≤s)
    (e : s+d+date i b k+1=n+713*k) : First y (d+date i b k) := by
  have f : Fits i b k := by unfold Fits;omega
  have r (t : Nat) : t+s+d=home (t+n) i b k := by unfold home;omega
  constructor
  · rw [inspect y (s+(d+date i b k)) _ (by omega),steps_add,
      show s+(d+date i b k)+(d+date i b k)=home ((d+date i b k)+n) i b k+date i b k by
        unfold home;omega]
    exact (h.openEast _).arrive f
  intro t q
  rw [inspect y (s+t) _ (by omega)]
  by_cases a : t<d
  · obtain ⟨p,g⟩ := h.cold
    exact quiet (g t) _ _ (by omega)
  rw [show steps (snapshot y (s+t)) t=steps (steps (snapshot y (s+t)) d) (t-d) by
        rw [←steps_add,Nat.add_sub_of_le (by omega)],
      show s+t+t=home (t+n) i b k+(t-d) by rw [←r];omega]
  exact (h.openEast _).before f (by omega)

theorem material (j : Nat) (q : j≤15) :
    Repeat.unscan (pulse.take j) Race.tail=idle (15-j%15) := by
  have one : Race.tail=Rec.concat minusBits.testBit 713 Race.tail := Plain.next
  have d : Repeat.unscan pulse Race.tail=Race.tail := by
    funext i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rw [one,Guard.Stable.preserve Guard.Stable.base,Rec.concat,Rec.concat]
      split
      · rfl
      exact ih _ (by omega)
  have w : fillTrace pulse Race.tail=Race.tail := by
    conv => lhs;rhs;rw [←d]
    rw [Repeat.packed]
  have v : Repeat.unscan (pulse.take j) Race.tail=fillTrace (pulse.drop j) Race.tail := by
    conv => lhs;rhs;rw [←w,←List.take_append_drop j pulse,fill_append]
    rw [Repeat.unpacked]
  · funext i
    let k := i/713
    let a := i%713
    have z : a<713 := by unfold a;omega
    have z1 : ∀i<713,Race.tail i=minusBits.testBit i :=
      fun i l=> (congrFun one i).trans (if_pos l)
    have g : drop (Repeat.unscan (pulse.take j) Race.tail) 713=Repeat.unscan (pulse.take j) Race.tail := by
      conv => lhs;arg 1;rhs;rw [one]
      rw [Guard.Stable.unpack (Guard.Stable.part Guard.Stable.base j),Rec.tail]
    have p (r : Nat) :
        Repeat.unscan (pulse.take j) Race.tail (713*r+a)=Repeat.unscan (pulse.take j) Race.tail a := by
      induction r with
      | zero => rw [Nat.mul_zero,Nat.zero_add]
      | succ r ih =>
        rw [show 713*(r+1)+a=713+(713*r+a) by omega]
        exact (congrFun g _).trans ih
    rw [show i=713*k+a by unfold a k;omega,p,v,Counter.fillLocalMany z1 _ a z,Repeat.many_ok,idle,
      show (713*k+a)%713=a by omega,slab,part]
    by_cases pos : j=0
    · subst j
      have h0 := Guard.Stable.base.2 ⟨a,z⟩
      rw [Repeat.many_ok] at h0
      exact h0
    rw [show 15-(15-j%15)%15=j by omega]

end Rule30.Grid.Revisit.ClockRail
