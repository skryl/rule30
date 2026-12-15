import Rule30.CompassGrowthChoice

/-!
At a returning transfer the lower tap selects which of two tests
will close the leg. The first and second passes need no labels in
the address rule, the register update or the observation delay.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open Ruler (frame same)
open Tally (Board)

variable (d : Deck)

structure Test (v : Visit) (j : Nat) (b : Bool) : Prop where
  bit : row d v (d.tap j)=b
  flag : row d v (d.tap j+2)=decide (v.age=d.finish j)
  write : frame (row d v) 1 (d.tap j)=(row d v (d.tap j) ^^ row d v (d.tap j+2))

theorem contact {v : Visit} (h : Valid d v) (j b : Nat) (hi : v.age≤d.finish j)
    (e : v.phase*d.period v.j=d.period j*(b+1)) :
    Test d v j (Tally.parity b) := by
  let q := d.tape.deeper j
  let a := d.finish j-v.age
  have lo : 0<v.age := Nat.lt_of_lt_of_le (d.bounds j).1 h.1
  have valid : a≤q.cap := by change d.finish j-v.age≤d.cap j;unfold Deck.finish;omega
  have r : q.r=d.tap j := rfl
  have g : ∀ i≥d.tap j, row d v i=q.row a b i := by
    rw [row,time,e];exact d.agrees _ _ lo hi
  refine ⟨(g _ (Int.le_refl _)).trans (q.literal valid b),?_,?_⟩
  · rw [g _ (by omega),←r,(q.wires valid b).1,Tally.flag]
    exact decide_eq_decide.mpr (by unfold a;omega)
  rw [same g 1 _ (Int.le_refl _),g _ (Int.le_refl _),g _ (by omega),←r,q.write valid]

theorem current {v : Visit} (h : Valid d v) (hi : v.age≤d.finish v.j) :
    Test d v v.j v.out := by
  have a := contact d h v.j (v.phase-1) hi (by
    have b : 0<v.phase := by unfold Visit.phase;cases v.out <;> cases v.second <;> decide
    rw [Nat.sub_add_cancel b,Nat.mul_comm])
  have u : Tally.parity (v.phase-1)=v.out := by
    unfold Visit.phase
    cases v.out <;> cases v.second <;> decide
  rwa [u] at a

theorem selector {v : Visit} (h : Valid d v) (o : v.out=false) :
    Test d v (v.j+1) (!v.second) := by
  have hi := Nat.le_trans h.2 (lower d v)
  cases s : v.second
  · exact contact d h _ 2 hi (by simp [Visit.phase,o,s,d.double];omega)
  exact contact d h _ 3 hi (by simp [Visit.phase,o,s,d.double];omega)

def address (j : Nat) (out : Bool) (x : Row) :=
  if out || x (d.tap (j+1)) then j else j+1

def delay (j : Nat) (out : Bool) (age : Nat) (x : Row) :=
  let i := address d j out x
  if x (d.tap i+2) then d.period i+d.start-age else 1

theorem selected {v : Visit} (h : Valid d v) :
    address d v.j v.out (row d v)=v.control ∧ Test d v v.control v.out := by
  cases o : v.out
  · have g := selector d h o
    cases s : v.second
    · have u : v.control=v.j := by simp [Visit.control,o,s]
      rw [u,←o]
      exact ⟨by simp [address,g.bit,o,s],current d h (by rw [←u];exact h.2)⟩
    have u : v.control=v.j+1 := by simp [Visit.control,o,s]
    rw [u]
    rw [s] at g
    exact ⟨by simp [address,g.bit],g⟩
  have u : v.control=v.j := by simp [Visit.control,o]
  rw [u,←o]
  exact ⟨by simp [address,o],current d h (by rw [←u];exact h.2)⟩

/-- The closing tap itself writes the next direction. Its flag
also determines whether the level changes and how long to wait. -/
theorem control {v : Visit} (h : Valid d v) :
    let x := row d v
    let k := address d v.j v.out x
    let r := d.tap k
    x r=v.out ∧ frame x 1 r=(next d v).out ∧
      (next d v).j=(if x (r+2) then k else v.j) ∧
      cost d v=delay d v.j v.out v.age x := by
  obtain ⟨a,g⟩ := selected d h
  dsimp only
  rw [delay,a,g.write,g.bit,g.flag,duration,next]
  split
  · rename_i z
    rw [decide_eq_true z]
    cases o : v.out <;> cases s : v.second <;> simp [turn,entry,Visit.control,o,s]
  rename_i z
  rw [decide_eq_false z]
  simp

/-- A high lower tap at returning zero repeats the transfer.
A low one permits the growth operation in the original table. -/
def action (j : Nat) (out : Bool) (x y : Nat) (raw : Row) :=
  if out || !(raw (d.tap (j+1))) then d.command j out x y
  else if y=0 then (j,true,x,y) else (j,false,x+1,y-1)

private theorem original {v : Visit} (h : Valid d v) (a : v.out=true ∨ v.second=true) :
    report d (next d v)=d.command v.j v.out (d.x v.point) (d.y v.point) := by
  have e : v.control=v.point.control := by
    rcases a with o|o <;> simp [Visit.control,Point.control,Visit.point,o]
  have valid : d.Valid v.point := ⟨h.1,by rw [←e];exact h.2⟩
  have u : (turn d v).point=d.change v.point := by
    rcases a with o|o
    · simp [turn,Deck.change,Visit.point,entry,Deck.entry,o]
    cases f : v.out <;> simp [turn,Deck.change,Visit.point,entry,Deck.entry,o,f]
  have f : (next d v).point=d.next v.point := by
    rw [next,Deck.next,←e]
    rw [show v.point.age=v.age from rfl]
    split
    · exact u
    rfl
  rw [report,f]
  exact d.command_step valid

theorem update {v : Visit} (h : Valid d v) :
    report d (next d v)=action d v.j v.out (d.x v.point) (d.y v.point) (row d v) := by
  by_cases o : v.out=true
  · rw [action,if_pos (by simp [o])]
    exact original d h (.inl o)
  have g := selector d h (Bool.eq_false_iff.mpr o)
  by_cases s : v.second=true
  · rw [action,if_pos (by simp [g.bit,s])]
    exact original d h (.inr s)
  rw [action,if_neg (by simp [o,s,g.bit])]
  have u : v.control=v.j := by simp [Visit.control,o,s]
  rw [next,u]
  have a := h.1
  have b := h.2
  rw [u] at b
  split
  · rename_i z
    simp [turn,o,s,report,Deck.report,entry,Visit.point,Deck.x,Deck.y,z,d.fixed]
  simp [report,Deck.report,Visit.point,Deck.x,Deck.y,o]
  split <;> simp <;> omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
