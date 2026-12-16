import Rule30.DoubleRelayBobbinTrackQuietRetry

/-! A head sample enters a blank corridor. Rule 30 copies the
actual bit to the east, one site per tick. On a high, the two bits
immediately to its west both alternate. This produces a repeated
0110, either spatial or vertical, on the unedited run. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
set_option Elab.async false

def Beam (x : Row) (t : Nat) (a : Int) (b : Bool) (r : Nat) :=
  run x t a=b ∧ ∀i,a<i → i≤a+↑r → run x t i=false

namespace Beam
variable {x : Row} {t r : Nat} {a : Int} {b : Bool}

theorem next (h : Beam x t a b r) (hr : 2≤r) :
    Beam x (t+1) (a+1) b (r-2) := by
  rw [Beam,run]
  constructor
  · rw [Rule30.step,Int.add_sub_cancel,h.1,h.2 _ (by omega) (by omega),
      h.2 _ (by omega) (by omega)]
    exact Bool.xor_false _
  intro i g w
  rw [Rule30.step,h.2 _ (by omega) (by omega),h.2 _ (by omega) (by omega),
    h.2 _ (by omega) (by omega)]
  rfl

theorem drift (h : Beam x t a b r) (j : Nat) (hr : 2*j≤r) :
    Beam x (t+j) (a+↑j) b (r-2*j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Nat.add_succ,Int.natCast_succ,←Int.add_assoc,show r-2*(j+1)=r-2*j-2 by omega]
    exact (ih (by omega)).next (by omega)

theorem crossing (h : Beam x t a b r) (j : Nat) (hr : 2*j≤r) :
    (∀i,i<j → run x (t+i) (a+↑j)=false) ∧ run x (t+j) (a+↑j)=b := by
  refine ⟨fun i l => ?_,(h.drift j hr).1⟩
  exact (h.drift i (by omega)).2 _ (by omega) (by omega)

def veto (x : Row) (t : Nat) (a : Int) : Row :=
  fun i => if i=a then !run x t i else run x t i

theorem edited (h : Beam x t a b r) : Beam (veto x t a) 0 a (!b) r := by
  constructor
  · simp [veto,h.1,run]
  intro i l u
  simp [veto,run,show i≠a by omega,h.2 i l u]

/-- The two inner cells are one column. The last sample is one site
east. The same leading three ticks also head the vertical variant. -/
def Bend (x : Row) (t : Nat) (a : Int) :=
  run x t (a+1)=false ∧ run x (t+1) (a+1)=true ∧
  run x (t+2) (a+1)=true ∧ run x (t+3) (a+2)=false

def Across (x : Row) (t : Nat) (a : Int) :=
  run x t (a-2)=false ∧ run x t (a-1)=true ∧
  run x t a=true ∧ run x t (a+1)=false

def Down (x : Row) (t : Nat) (a : Int) :=
  run x t (a+1)=false ∧ run x (t+1) (a+1)=true ∧
  run x (t+2) (a+1)=true ∧ run x (t+3) (a+1)=false

theorem toggle (h : Beam x t a true r) :
    run x (t+1) (a+1-1)= !run x t (a-1) ∧
    run x (t+1) (a+1-2)= !run x t (a-2) := by
  rw [run,Int.add_sub_cancel,show a+1-2=a-1 by omega,Rule30.step,Rule30.step,
    show a-1-1=a-2 by omega,Int.sub_add_cancel,h.1]
  simp [localRule]

theorem bend (h : Beam x t a b r) (hr : 6≤r) :
    Bend x t a ↔ b=true ∧ run x t (a-1)=true := by
  have d := h.next (by omega)
  cases b
  · simp [Bend,d.1]
  have e := d.next (by omega)
  have f := e.toggle.1
  have g := d.toggle.1
  have z := h.toggle.1
  rw [show a+1+1+1-1=a+2 by omega,g,z,Bool.not_not] at f
  rw [show a+1+1-1=a+1 by omega,z,Bool.not_not] at g
  rw [Bend,d.1,g,f,h.2 _ (by omega) (by omega)]
  simp

theorem form (h : Beam x t a b r) (hr : 6≤r) (p : Bend x t a) :
    (Across x t a ↔ run x t (a-2)=false) ∧
    (Down x t a ↔ run x t (a-2)=true) := by
  obtain ⟨rfl,u⟩ := (h.bend hr).mp p
  have d := h.next (by omega)
  have e := d.next (by omega)
  have f := e.toggle.2
  rw [show a+1+1+1-2=a+1 by omega,d.toggle.2,h.toggle.2,Bool.not_not] at f
  simp [Across,Down,f,h.1,u,p.1,p.2.1,p.2.2.1]

theorem pair (h : Beam x t a b r) (hr : 8≤r) :
    (Bend x t a ∨ Bend x (t+1) (a+1) ↔ b=true) ∧
      ¬(Bend x t a ∧ Bend x (t+1) (a+1)) := by
  rw [h.bend (by omega),(h.next (by omega)).bend (by omega)]
  cases b
  · simp
  rw [h.toggle.1]
  cases run x t (a-1) <;> simp

theorem packet (h : Beam x t a b r) (hr : 8≤r) :
    (∃j : Nat,j≤1 ∧ Bend x (t+j) (a+↑j) ∧
      (Across x (t+j) (a+↑j) ∨ Down x (t+j) (a+↑j))) ↔ b=true := by
  constructor
  · rintro ⟨j,u,f,_⟩
    exact (((h.drift j (by omega)).bend (by omega)).mp f).1
  intro g
  have v : ∃j : Nat,j≤1 ∧ Bend x (t+j) (a+↑j) := by
    rcases (h.pair hr).1.mpr g with e|e
    · exact ⟨0,by decide,by simpa⟩
    exact ⟨1,by decide,by simpa⟩
  obtain ⟨j,l,d⟩ := v
  have f := (h.drift j (by omega)).form (by omega) d
  refine ⟨j,l,d,?_⟩
  rw [f.1,f.2]
  cases run x (t+j) (a+↑j-2) <;> simp

theorem repeat_two (h : Beam x t a b r) (hr : 10≤r) :
    Bend x (t+2) (a+2) ↔ Bend x t a := by
  have d := h.next (by omega)
  have e := d.next (by omega)
  rw [show a+2=a+1+1 by omega,e.bend (by omega),h.bend (by omega)]
  cases b
  · simp
  rw [d.toggle.1,h.toggle.1,Bool.not_not]

end Beam
end Rule30.DoubleRelay.Bobbin.Track.Quiet
