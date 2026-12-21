import Rule30.Simulation
import Rule30.BobbinLogicTailPrimeRotorStart

/-!
Two fixed sites, observed at every tick starting at zero. Their first
disagreement selects the answer row on the same ordinary orbit. Neither
the time nor a moving address belongs to the detector. Later rows are
unrestricted.
-/
namespace Rule30.Selector.Weighted.Receiver.Live
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Field.Pair.Prime.Rotor (feed)
open Field.Pair.Prime.Rotor.Table (inside)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option Elab.async false

variable {w : List Nat} {a : Tape} {t j : Nat}

def extra (w : List Nat) := 316+delay w/40
def extent (w : List Nat) := wall w+29560+168*w.sum+224*extra w
def shift (w : List Nat) : Int := basepoint w-80*↑(extra w)
def cells (w : List Nat) (a : Tape) : Tape :=
  fun j => if j≤extent w then installed w a j else false
def row (w : List Nat) (a : Tape) : Row :=
  fun p => RingScan.row (cells w a) (p+shift w)
def wireAt (w : List Nat) (p : Int) := wire (times w) (p+shift w)
def pinAt (w : List Nat) (i : Nat) : Int := site (times w) i-shift w
def event (w : List Nat) (a : Tape) := whenAt w (total w a)+144*extra w
def limit (w : List Nat) := whenAt w w.sum+144*extra w
def output (f : Fin 16) : Int := -8948-↑(Pair.Prime.Rotor.Table.pin f)
def fires (x : Row) := x (-10970)≠x (-10984)

private theorem shift_run (w : List Nat) (a : Tape) (t : Nat) (p : Int) :
    Rule30.run (row w a) t p=Rule30.run (RingScan.row (cells w a)) t (p+shift w) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

private theorem same (w : List Nat) (a : Tape) (t : Nat) (l : j≤extent w) :
    steps (installed w a) t j=steps (cells w a) t j :=
  Machine.Fixed.tickSame (n:=extent w+1) (fun r e => (if_pos (by omega)).symm) t j (by omega)

private theorem tap (w : List Nat) (a : Tape) (t : Nat) (p : Int) (l : j≤extent w)
    (e : p+shift w=↑t-↑j) :
    Rule30.run (row w a) t p=steps (installed w a) t j := by
  rw [shift_run,e,same _ _ t l]
  exact Machine.ordinary _ _ _

def side (w : List Nat) := wall w+10970+80*extra w-delay w

private theorem safe (w : List Nat) : 2*delay w+25200≤80*extra w := by
  unfold extra
  omega

private theorem compare (a : Tape) (l : t≤event w a) :
    fires (Rule30.run (row w a) t) ↔
    steps (installed w a) t (side w+t)≠steps (installed w a) t (side w+t+14) := by
  have u := safe w
  have v := Timer.limited w a
  unfold event whenAt at l
  rw [fires,tap (j:=side w+t) _ _ _ _ (by unfold side extent;omega)
       (by unfold side shift basepoint;omega),
    tap (j:=side w+t+14) _ _ _ _ (by unfold side extent;omega)
       (by unfold side shift basepoint;omega)]

/-- The preloaded cells around the two sites stay periodic throughout
startup, even before the weighted count has formed. -/
private theorem startup (w : List Nat) (a : Tape) (l : t≤delay w+17268) :
    steps (installed w a) t (side w+t)=steps (installed w a) t (side w+t+14) := by
  have u := safe w
  change steps (steps (prewarm w a) 8) t _=steps (steps (prewarm w a) 8) t _
  rw [←steps_add]
  exact period (stockBefore w a) (by unfold side;omega)

/-- First disagreement on all ticks from the initial row. -/
theorem first (a : Tape) (h : t≤event w a) :
    fires (Rule30.run (row w a) t) ↔ t=event w a := by
  rw [compare a h]
  unfold event whenAt at h ⊢
  by_cases l : t≤delay w+17268
  · exact iff_of_false (fun q => q (startup w a l)) (by omega)
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show delay w+17268≤t by omega)
  obtain ⟨g,r⟩ := memory w a
  have f := (feed (by unfold wall;omega) g r).event (extra w) (t:=d) (by omega)
  have u := safe w
  rw [←steps_add,←steps_add,←Nat.add_assoc (delay w),e.symm,show wall w+27524+(714+80*extra w)+d=
      side w+t by unfold side;omega] at f
  rw [f]
  omega

theorem read (w : List Nat) (a : Tape) (f : Fin 16) :
    Rule30.run (row w a) (event w a) (output f)=f.val.testBit (total w a%4) := by
  obtain ⟨g,r⟩ := memory w a
  have k := (feed (by unfold wall;omega) g r).table (extra w) f
  rw [←steps_add,←steps_add] at k
  have z := Timer.limited w a
  have u := Pair.Prime.Rotor.Table.inside f
  rw [tap (j:=wall w+27524+224*extra w+(168*total w a+Pair.Prime.Rotor.Table.pin f))
      _ _ _ _ (by unfold extent;omega) (by unfold event whenAt output shift basepoint;omega),
      event,whenAt,show delay w+18576+168*total w a+144*extra w=
      delay w+(17268+(1308+168*total w a+144*extra w)) by omega]
  exact k

theorem bounded (w : List Nat) (a : Tape) : event w a≤limit w := by
  have h := Timer.limited w a
  unfold event limit whenAt
  omega

def First (x : Row) (t : Nat) :=
  fires (Rule30.run x t) ∧ ∀u<t,¬fires (Rule30.run x u)

theorem exactly (w : List Nat) (a : Tape) (t : Nat) :
    First (row w a) t ↔ t=event w a := by
  constructor
  · rintro ⟨h,l⟩
    by_cases e : t≤event w a
    · exact (first a e).mp h
    exact False.elim (l (event w a) (by omega) ((first a (Nat.le_refl _)).mpr rfl))
  · intro e
    subst t
    refine ⟨(first a (Nat.le_refl _)).mpr rfl,?_⟩
    exact fun u l h => Nat.ne_of_lt l ((first a (Nat.le_of_lt l)).mp h)

theorem answer (e : First (row w a) t) (f : Fin 16) :
    Rule30.run (row w a) t (output f)=f.val.testBit (total w a%4) := by
  rw [(exactly w a t).mp e,read]

theorem outside (w : List Nat) (a : Tape) (p : Int)
    (l : p < -↑(extent w)-shift w ∨ -shift w<p) : row w a p=false := by
  rw [row,RingScan.row,cells]
  split
  · rfl
  exact if_neg (by omega)

theorem wired (w : List Nat) (p : Int) :
    Wire (wireAt w p) (fun a => row w a p) := by
  unfold wireAt
  by_cases l : -↑(extent w)≤p+shift w
  · have h (a : Tape) : row w a p=RingScan.row (installed w a) (p+shift w) := by
      rw [row,RingScan.row,RingScan.row,cells]
      split
      · rfl
      exact if_pos (by omega)
    simp only [h]
    exact literal w _
  have z : wire (times w) (p+shift w)=none := by
    cases c : wire (times w) (p+shift w) with
    | none => rfl
    | some i =>
      obtain ⟨b,e⟩ := wire_eq.mp c
      have u := contained (times w) b
      unfold cut at u
      unfold extent wall at l
      omega
  rw [z]
  exact fun a b => (outside _ a _ (.inl (by omega))).trans (outside _ b _ (.inl (by omega))).symm

theorem assigned (w : List Nat) (p : Int) :
    wireAt w p=some j ↔ j<w.length ∧ p=pinAt w j := by
  rw [wireAt,wire_eq,pinAt]
  simp only [times,List.length_map];omega

theorem input (a : Tape) (h : j<w.length) : row w a (pinAt w j)=a j := by
  have e := wired w (pinAt w j)
  rw [(assigned _ _).mpr (And.intro h rfl)] at e
  exact e a

theorem resources (w : List Nat) :
    extent w+1=102939+2550*w.length+3616*w.sum ∧
    limit w=65740+1656*w.length+2376*w.sum := by
  have g := costs w
  unfold edge whenAt at g
  unfold extent limit extra whenAt
  omega

/-- A single positive word detector is enough for the first event. -/
def bell : Detector :=
  ⟨-10984,[false,true,false,true,false,false,false,true,true,true,true,true,false,false,true],
    by decide⟩

theorem alarm (x : Row) (h : bell.fires x) : fires x := by
  have l : x (-10984)=false := h ⟨0,by decide⟩
  have r : x (-10970)=true := h ⟨14,by decide⟩
  rw [fires,l,r]
  decide

theorem sound (w : List Nat) (a : Tape) :
    bell.fires (Rule30.run (row w a) (event w a)) := by
  intro j
  let k : Fin 15 := ⟨14-j.val,by omega⟩
  have b : ∀i : Fin bell.pattern.length,
      Pair.Prime.Rotor.mark.testBit (14-i.val)=bell.pattern.get i := by decide +kernel
  have l : j.val<15 := j.isLt
  obtain ⟨g,r⟩ := memory w a
  have v := (feed (by unfold wall;omega) g r).print (extra w) k
  rw [←steps_add,←steps_add] at v
  have z := Timer.limited w a
  have s : bell.start= -10984 := rfl
  rw [tap (j:=wall w+27524+2022+168*total w a+224*extra w+k.val) _ _ _ _
      (by unfold extent;omega)
      (by unfold event whenAt shift basepoint k;simp only [s];omega),
      event,whenAt,show delay w+18576+168*total w a+144*extra w=
      delay w+(17268+(1308+168*total w a+144*extra w)) by omega]
  exact v.trans (b j)

/-- Earliest hit in the repository's ordinary fixed-word detector API. -/
theorem earliest (w : List Nat) (a : Tape) (t : Nat) :
    (bell.fires (Rule30.run (row w a) t) ∧
      ∀u<t,¬bell.fires (Rule30.run (row w a) u)) ↔ t=event w a := by
  constructor
  · rintro ⟨h,l⟩
    by_cases e : t≤event w a
    · exact (first a e).mp (alarm _ h)
    exact False.elim (l (event w a) (by omega) (sound _ _))
  · intro e
    subst t
    refine ⟨sound w a,?_⟩
    exact fun u l h => Nat.ne_of_lt l ((first a (Nat.le_of_lt l)).mp (alarm _ h))

/-- The pure period-fourteen field cannot write this word. -/
theorem quiet (x : Row) (h : ∀p,x p=x (p+14)) : ¬bell.eventually x := by
  have p (u : Nat) (j : Int) : Rule30.run x u j=Rule30.run x u (j+14) := by
    induction u generalizing j with
    | zero => exact h _
    | succ u ih =>
      rw [Rule30.run,Rule30.step,Rule30.step,
        ih (j-1),ih j,ih (j+1),show j-1+14=j+14-1 by omega,show j+1+14=j+14+1 by omega]
  rintro ⟨u,g⟩
  have z := p u (-10984)
  rw [show (-10984:Int)+14= -10970 by omega] at z
  exact alarm _ g z.symm

end Rule30.Selector.Weighted.Receiver.Live
