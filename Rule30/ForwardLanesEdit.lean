import Rule30.ForwardLanesCycle

/-!
Reverse just the B command after the first write, keeping both
payloads and every other cell at their actual values. The first
choice stays fixed, the second reverses on every visit, and the
reloaded C reverses on alternating visits. The uses of passes below
recover an equivalent launch for the proof. The comparison from
the edit itself uses forward ticks only.
-/
namespace Rule30.ForwardLanes
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through flipSite earlier)

def alter (v : Triple) (q : Bool) : Triple := ⟨v.a,!v.b,v.c ^^ q⟩

def Schedule.restore (s : Schedule) (v : Triple) : Triple :=
  ⟨v.a,v.b,v.c ^^ s.main v.a⟩

theorem Schedule.inverse (s : Schedule) (mu : Bool) (l w y : Cells) (z : Triple)
    (h : Toggles s mu l w y z) : s.restore (take w)=take l := by
  have c := congrArg Pair.left h.2.2.1
  change w.c=(l.c ^^ s.main l.a) at c
  simp [restore,take,h.1,h.2.1,c]

theorem Schedule.alter_step (s : Schedule) (mu q : Bool) (v : Triple) :
    s.act mu (alter v q)=alter (s.act mu v) (!q) := by
  simp [act,alter,other,Bool.not_xor,Bool.xor_not,Bool.xor_assoc,
    Bool.xor_left_comm,Bool.xor_comm]

def editedLaunch (b : Block) (x : Tape) :=
  passes (flipSite (steps x (firstAt b)) (b.d+2)) (firstAt b)

variable {b : Block} {x y : Tape}

theorem edit_base (h : Active b) (a : Through x b.base b.d) :
    Through (editedLaunch b x) b.base b.d ∧
    state b (editedLaunch b x) 0=alter (state b x 0) false := by
  let z := flipSite (steps x (firstAt b)) (b.d+2)
  have p : Through z (steps b.base (firstAt b)) b.d :=
    fun i t => (earlier _ (show b.d<b.d+2 by omega) i t).trans (a.time _ _ t)
  have e : Through (editedLaunch b x) b.base b.d :=
    lift (s:=b.slot) (x:=b.base) (z:=b.base) (fun _ _ => rfl) p
  have j : take (mid b (editedLaunch b x))=alter (take (mid b x)) false := by
    simp [mid,Block.view,editedLaunch,cancel,frame,take,cells,flipSite,alter]
  refine ⟨e,?_⟩
  unfold state Block.visits Place.visit
  rw [Nat.mul_zero,steps,steps,
    ←Schedule.inverse _ _ _ _ _ _ (operation h e).2.2.1,
    ←Schedule.inverse _ _ _ _ _ _ (operation h a).2.2.1,j]
  simp [Schedule.restore,alter]

theorem edit_ticks (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    state b (editedLaunch b x) k=alter (state b x k) (decide (k%2=1)) := by
  obtain ⟨p,r⟩ := edit_base h a
  induction k with
  | zero => exact r
  | succ k ih =>
    rw [next h p,next h a,ih,Schedule.alter_step]
    congr 1
    by_cases e : k%2=1
    · simp [e,show ¬(k+1)%2=1 by omega]
    simp [e,show (k+1)%2=1 by omega]

theorem edit_choices (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    let y := editedLaunch b x
    one b y k=one b x k ∧ two b y k=(!two b x k) ∧
    select b y k=(select b x k ^^ decide (k%2=1)) := by
  dsimp only [one,two,select,address]
  change _ ∧ _ ∧ (dates b).address (state b (editedLaunch b x) k)=
    ((dates b).address (state b x k) ^^ decide (k%2=1))
  rw [edit_ticks h a]
  simp [alter,Schedule.other,Schedule.address,Bool.not_xor,Bool.xor_assoc,Bool.xor_comm,
    Bool.xor_left_comm]

/-- Future D/E choice at visit k+1 after the B edit on visit zero. -/
def directs (b : Block) (w : Tape) (k : Nat) (q : Bool) :=
  (b.view w (b.period*(k+1)+afterAt b-firstAt b)).targets=
    (b.view w (b.period*(k+1)+beforeAt b-firstAt b)).targets.toggle q

theorem directs_on (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    directs b (steps x (firstAt b)) k (select b x (k+1)) := by
  have z := (operation h (h.circuit.retain a (k+1))).2.2.2.2
  have := ordered h
  have f (t : Nat) : b.view (steps x (firstAt b)) (b.period*(k+1)+t-firstAt b)=
      b.view (b.slot.visit x (k+1)) t := by
    have e : firstAt b≤b.period*(k+1)+t := by rw [Nat.mul_succ];omega
    rw [Block.view,←steps_add,Nat.add_sub_of_le e,steps_add]
    rfl
  rw [directs,f,f]
  exact z

theorem change_B (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    let w := steps x (firstAt b)
    let q := select b x (k+1)
    directs b w k q ∧ directs b (flipSite w (b.d+2)) k (q ^^ decide (k%2=0)) := by
  have p := directs_on h (edit_base h a).1 k
  rw [(edit_choices h a (k+1)).2.2,editedLaunch,cancel,
    show decide ((k+1)%2=1)=decide (k%2=0) by simp;omega] at p
  exact ⟨directs_on h a k,p⟩

end Rule30.ForwardLanes
