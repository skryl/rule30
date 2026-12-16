import Rule30.PentaTollSwiftRepeatCone

/-! Ordinary Rule 30 at every site except one, and at that site
except for the single assignment on each open turn. -/
namespace Rule30.Penta.Toll.Swift.Port
set_option Elab.async false
set_option maxHeartbeats 3000000

def changeAt (x : Row) (c : Rule) (b : Bool) (t : Nat) :=
  if c.admit=true ∧ t=138730 then put x 220 b else x

theorem inside (x : Row) (c : Rule) (b : Bool) (t : Nat) :
    slot x c b (t+1)=changeAt (Rule30.step (slot x c b t)) c b (t+1) := by
  unfold slot changeAt
  by_cases a : c.admit=true
  · by_cases l : t<138730
    · by_cases e : t+1=138730
      · rw [if_pos ⟨a,by omega⟩,if_pos ⟨a,e⟩,if_neg (by omega),e,Nat.sub_self,
          run,write,←e,run]
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),run]
    rw [if_pos ⟨a,by omega⟩,if_neg (by omega),if_pos ⟨a,by omega⟩,
      show t+1-138730=t-138730+1 by omega,run]
  rw [if_neg (fun h => a h.1),if_neg (fun h => a h.1),if_neg (fun h => a h.1),run]

theorem last (x : Row) (c : Rule) (b : Bool) :
    slot x c b length=next x c b := by
  rw [slot,next]
  cases c.admit <;> rfl

variable {p : Program} {d : Nat} {v : Nat → Bool} {f : Stream}

theorem atSlot (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream)
    (j r : Nat) (a : r<length) :
    film p d v f (length*j+r)=slot (f j) (p j) (raw v d f (j+1)) r := by
  rw [film,Nat.mul_add_div (by unfold length;decide),Nat.div_eq_of_lt a,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt a]

theorem start (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) (j : Nat) :
    film p d v f (length*j)=f j := by
  have z := atSlot p d v f j 0 (by unfold length;decide)
  rw [Nat.add_zero,slot,if_neg (by omega),run] at z
  exact z

theorem Runs.tick (h : Runs p d v f) (j r : Nat) (a : r<length) :
    film p d v f (length*j+r+1)=
      changeAt (Rule30.step (film p d v f (length*j+r))) (p j) (raw v d f (j+1)) (r+1) := by
  rw [atSlot _ _ _ _ j r a,←inside,Nat.add_assoc]
  by_cases l : r+1<length
  · exact atSlot _ _ _ _ _ _ l
  rw [show r+1=length by omega,←Nat.mul_succ,start,h.step,last]

theorem Runs.untouched (h : Runs p d v f) (t : Nat) (i : Int) (a : i≠220) :
    film p d v f (t+1) i=Rule30.step (film p d v f t) i := by
  have z := h.tick (t/length) (t%length) (Nat.mod_lt _ (by unfold length;decide))
  rw [Nat.div_add_mod,changeAt] at z
  rw [z]
  split
  · rw [put,if_neg a]
  rfl

theorem assigned (d : Nat) (v : Nat → Bool) (f : Stream) (j : Nat) (a : (p j).admit=true) :
    film p d v f (length*j+138730) 220=raw v d f (j+1) := by
  rw [atSlot _ _ _ _ _ _ (by unfold length;decide),slot,if_pos ⟨a,Nat.le_refl _⟩,
    Nat.sub_self,run,write,put,if_pos rfl]

/-- An exact remaining condition. All checks concern the ordinary
next bit before any assignment, including intended low deliveries. -/
def Arrives (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) :=
  ∀j,(p j).admit=true → new (f j)=raw v d f (j+1)

theorem Runs.unedited (h : Runs p d v f) :
    film p d v f=run (f 0) ↔ Arrives p d v f := by
  constructor
  · intro e j a
    have z := assigned d v f j a
    have g := start p d v f j
    rw [e] at g z
    rw [new,←g,←run_add]
    exact z
  intro b
  have same (j t : Nat) : slot (f j) (p j) (raw v d f (j+1)) t=run (f j) t := by
    rw [slot]
    split
    · rename_i a
      have e : write (f j) (raw v d f (j+1))=run (f j) 138730 := by
        funext i
        rw [write,put]
        split
        · rename_i r;subst i;exact (b _ a.1).symm
        rfl
      rw [e,←run_add,Nat.add_sub_of_le a.2]
    rfl
  have k (j : Nat) : f j=run (f 0) (length*j) := by
    induction j with
    | zero => rw [Nat.mul_zero,run]
    | succ j ih =>
      rw [h.step,←last,same,ih,Nat.mul_succ,run_add]
  funext t
  rw [film,same,k,←run_add,Nat.div_add_mod]

end Rule30.Penta.Toll.Swift.Port
