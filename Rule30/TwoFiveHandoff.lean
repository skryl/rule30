import Rule30.TwoFiveStation

/-!
Any earlier computation can arrive at a five-state program. The
finite periodic overlap at arrival pulls back to a wide enough quiet
strip at time zero. No assumptions on earlier commands, operands or
earlier controller states enter the exclusion proof.
-/
namespace Rule30.Two.Feedback.Five.Handoff
open Control Recurrent Recurrent.Line Packet Plan.Packed Routing Routing.Op
open Wall (place stripe)

private def wide (x : Row) : Op := ⟨13,26,pack (fun i => x (-26+i)) 26,13⟩

private theorem safe (x : Row) : (wide x).Safe := by
  refine ⟨by change 13≤13;decide,by change 26≤2*13;decide,?_⟩
  intro i j
  have h : j.val=0 := by have e := j.isLt;change j.val<1 at e;omega
  rw [h]
  simp [Op.guard,agree,Op.reach,wide,ones]

private theorem present (x : Row) : (wide x).Present x := by
  intro i hi
  simp [wide,pack_bit,show i<26 from hi]

private theorem pull {x y : Row} {r n : Nat} (h : Pins (turn x) r y)
    (a : Tail y n) (u : 7≤r) (v : 0<n) :
    ∃ z, Pins x (19+r) z ∧ Tail z (n+1) := by
  let target : Row := fun i => y (i-7)
  let z := (wide x).load target
  have f := ready (safe x) target
  have e : Pins ((wide x).turn x) (r-7) ((wide x).turn z) := by
    intro i lo hi
    rw [f.2 i hi]
    change run x 13 (i+13-26)=y (i-7)
    rw [show i+13-26=i-7-6 by omega]
    exact h _ (by omega) (by omega)
  have l := recover (safe x) (present x) f.1 e
  rw [show (wide x).width+(r-7)=19+r by change 26+(r-7)=_;omega] at l
  refine ⟨z,l,pull_tail ?_⟩
  intro i hi
  have g := f.2 (i+7) (by omega)
  change run z 13 (i+7+13-26)=y (i+7-7) at g
  rw [show i+7+13-26=i-6 by omega,show i+7-7=i by omega] at g
  exact g.trans (a i hi)

theorem rewind {x y : Row} {m r n : Nat} (h : Pins (frame x m) r y)
    (a : Tail y n) (u : 7≤r) (v : 0<n) :
    ∃ z, Pins x (19*m+r) z ∧ Tail z (n+m) := by
  induction m generalizing y r n with
  | zero =>
    rw [frame_zero] at h
    rw [Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    exact ⟨y,h,a⟩
  | succ m ih =>
    rw [frame_step] at h
    obtain ⟨z,e,t⟩ := pull h a u v
    rw [show 19*(m+1)+r=19*m+(19+r) by omega,show n+(m+1)=n+1+m by omega]
    exact ih e t (by omega) (by omega)

def span (m : Nat) (d : Device) := m+d.turns
def delay (m : Nat) (d : Device) := 2048*span m d
def date (m : Nat) (d : Device) := 13*(span m d+delay m d)+4
def endTape (m : Nat) (d : Device) := Seal.tape (Line.clock (delay m d) stripe)
def board (m : Nat) (d : Device) (x : Row) := place x (span m d+delay m d)

theorem guarded {m : Nat} {d : Device} {x : Row} {s : State}
    (h : d.Live (frame x m) (endTape m d) s) :
    Guard.Clear x (span m d) (delay m d) := by
  let k := delay m d
  have p := Dense.pins d.safe
    (Dense.pins Seal.safe (Pad.preserve_clock (command_word k stripe) 41))
  have a := Dense.tail d.safe
    (Dense.tail Seal.safe (clock_tail (y:=ground) (n:=0) (fun _ _ => rfl) 41))
  rw [show Seal.codes.length=65 by decide,
      show 0+41+65+d.tape.length=d.turns by unfold Device.turns Device.cost;omega] at a
  rw [show Seal.codes.length=65 by decide,show 19*d.tape.length+(19*65+(19*41+19*k))=
      19*d.turns+19*k by unfold Device.turns Device.cost;omega] at p
  have b : Pins (frame x m) (19*d.turns+19*k) (Dense.load d.tape (Seal.tape ground)) := by
    intro i lo hi
    exact (h.base i hi).trans (p i lo hi)
  have u : 0<d.turns := by unfold Device.turns;omega
  obtain ⟨z,q,g⟩ := rewind b a (by omega) u
  rw [show 19*m+(19*d.turns+19*k)=19*span m d+19*k by unfold span;omega] at q
  rw [Nat.add_comm,← span] at g
  exact Guard.far q g (by unfold delay span;omega) (by unfold delay;omega)

/-- The remaining physical time and displacement after a possible
    edit on a row at tick u. -/
def arrival (m u : Nat) (v : Row) : Row := fun i => run v (13*m-u) (i-6*m)

theorem resumed {m u : Nat} {d : Device} {x v : Row} {s : State}
    (c : Guard.Clear x (span m d) (delay m d)) (l : u≤13*m)
    (a : ∀ i< -(u:Int), v i=run x u i)
    (h : d.Live (arrival m u v) (endTape m d) s) (t : Nat) :
    detector.fires (run (board m d v) t) ↔ u+t=date m d ∧ d.action s=0 := by
  by_cases e : u+t<13*span m d
  · exact iff_of_false (c.edited (x:=x) (fun _ _ => rfl) (by omega) a) (by unfold date;omega)
  have r := Seal.transfer (d.run h)
  rw [← frame_add,show d.tape.length+106=d.turns by rfl] at r
  have j : run (board m d v) (13*span m d-u)=
      place (frame (arrival m u v) d.turns) (delay m d) := by
    funext i
    unfold board place frame arrival
    rw [translate,translate,show 13*span m d-u=13*m-u+13*d.turns by unfold span;omega,
      run_add]
    congr 1
    unfold span
    omega
  have b := Nat.le_add_right m d.turns
  change m≤span m d at b
  rw [show t=(13*span m d-u)+(t-(13*span m d-u)) by omega,run_add,j,
    Five.finish r (by unfold delay;omega)]
  exact and_congr (by unfold date;omega) (by simp)

theorem pulse {m : Nat} {d : Device} {x : Row} {s : State}
    (h : d.Live (frame x m) (endTape m d) s) (t : Nat) :
    detector.fires (run (board m d x) t) ↔ t=date m d ∧ d.action s=0 := by
  have a : d.Live (arrival m 0 x) (endTape m d) s := h
  simpa only [Nat.zero_add] using
    resumed (guarded h) (by omega : 0≤13*m) (fun _ _ => rfl) a t

private theorem previous {m k : Nat} {x : Row} (h : Pad.Fixed (frame x m) k) :
    Pad.Fixed x (m+k) := by
  induction m generalizing k with
  | zero => rw [frame_zero] at h;rw [Nat.zero_add];exact h
  | succ m ih =>
    rw [frame_add] at h
    rw [show m+1+k=m+(k+1) by omega]
    exact ih (Pad.pull (y:=frame (frame x m) 1) (fun _ _ => rfl) h)

theorem exterior {m : Nat} {d : Device} {x : Row} {s : State}
    (h : d.Live (frame x m) (endTape m d) s) :
    Pad.Fixed x (span m d+delay m d) := by
  rw [span,Nat.add_assoc]
  apply previous
  intro i hi
  exact (h.base i (by omega)).trans (d.exterior _ i hi)

end Rule30.Two.Feedback.Five.Handoff
