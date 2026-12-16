import Rule30.DoubleRelayBobbinTrackHeddlePaceTagSource
import Rule30.DoubleRelayBobbinTrackHeddlePaceGap

/-! Every symbol of the generated word at one fixed gate. Sites -1 and 2 must both be low to enable the reader. Site 5 carries the head and controls the physical signal two ticks later. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 2500000

def off (x : Row) := x (-1) || x 2
def clock (x : Row) := if off x then none else some (x 5)
def atTick (k : Nat) := 23+11*k
def raw (x : Row) (k : Nat) := run x (atTick k) 5

variable {x : Row}

theorem enabled (h : Hold.Safe x true) (t : Nat) :
    off (run x t)=false ↔ t%11=1 := by
  rw [off,(h.1.always t).east,show run x t 2=Hold.out true t from h.trace t]
  have g : ∀i : Fin 11,((pad i.val).testBit 2 || Hold.out true i.val)=false ↔ i.val=1 := by decide
  simpa only [Hold.out,Nat.mod_mod] using g ⟨t%11,by omega⟩

theorem event (h : Hold.Safe x true) (k : Nat) :
    raw x k=true ↔ contact x (k+2) := by
  rw [raw,atTick,show 23+11*k=11*(k+2)+1 by omega,run_add]
  exact port (h.cycle _)

theorem cause (h : Hold.Safe x true) (k : Nat) (u : Bool) :
    let y := Settle.put (run x (atTick k)) 5 u
    run y 1 4=u ∧ run y 2 3= !u ∧ (signal y 2 ↔ u=true) := by
  rw [atTick,show 23+11*k=11*(k+2)+1 by omega,run_add]
  have s := h.cycle (k+2)
  exact ⟨(channel s u).1,(channel s u).2,use s u⟩

variable (east : Row) (v : Data)

theorem arrives (j : Fin 3) :
    contact (board east v) (turn v (j.val+1)) := by
  have l : turn v (j.val+1)≤turn v 3 := by
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    all_goals simp only [Fin.val_zero,Fin.val_one,Fin.reduceFinMk,turn] <;> omega
  exact (schedule east v _ l).mpr ⟨j.val+1,by omega,rfl⟩

theorem digitsRead (j : Fin 3) (i : Nat) (l : i<gap (v j)) :
    raw (board east v) (turn v j.val+i)=decide (i+2=gap (v j)) := by
  have r := held east v
  have u := arrives east v j
  rw [next] at u
  have q : gap (v j)≤3 := by unfold gap;split <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [event r,decide_eq_true_eq]
  constructor
  · intro f
    apply Classical.byContradiction
    intro g
    by_cases b : i+2>gap (v j)
    · exact noNext r u (by rwa [show turn v j.val+gap (v j)+1=turn v j.val+i+2 by omega])
    exact noNext r f (by rwa [show turn v j.val+i+2+1=turn v j.val+gap (v j) by omega])
  intro e
  rwa [show turn v j.val+i+2=turn v j.val+gap (v j) by omega]

theorem complete (k : Nat) (l : k<turn v 3) :
    head v (6+k)=some (raw (board east v) k) := by
  obtain ⟨j,i,g,rfl⟩ := cover v l
  rw [digitsRead east v j i g,←Nat.add_assoc]
  exact (heads v j i g).1.trans (heads v j i g).2

theorem exactRead (t : Nat) (a : 23≤t) (z : t<atTick (turn v 3)) (b : Bool) :
    clock (run (board east v) t)=some b ↔
    ∃k,k<turn v 3 ∧ t=atTick k ∧ head v (6+k)=some b := by
  have g := enabled (held east v) t
  unfold atTick at z
  constructor
  · intro f
    have l : off (run (board east v) t)=false := by
      cases e : off (run (board east v) t) <;> simp_all [clock]
    have p := g.mp l
    let k := (t-23)/11
    have d : t=atTick k := by unfold atTick k;omega
    have s : k<turn v 3 := by unfold k;omega
    refine ⟨k,s,d,?_⟩
    rw [complete east v k s,raw,←d]
    simpa only [clock,l,Bool.false_eq_true,if_false] using f
  rintro ⟨k,l,d,f⟩
  have e := g.mpr (by unfold atTick at d;omega)
  rw [complete east v k l,raw,←d] at f
  simpa only [clock,e,Bool.false_eq_true,if_false] using f

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
