import Rule30.CompassFourProgram

/-!
With independent raw inputs on the four rays 5,4,1,0 this library
attains the exact upper bound, even if arbitrary exterior cells,
spacer values and observation times are allowed in the comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four
open Ruler

/-- Overwrite only the four data bits of a common row. -/
def load (z : Row) (s : State) : Row := fun j =>
  if j=5 then s.d else if j=4 then s.b else if j=1 then s.a else if j=0 then s.c else z j

def observed (z : Row) (t : Nat) (s : State) := read (frame (load z s) t)

theorem load.read (z : Row) (s : State) : Four.read (load z s)=s := by
  simp [Four.read,load]

/-- Holding all inputs strictly to the right fixed leaves only a
possible XOR at the observed ray. -/
theorem toggle {x y : Row} {i : Int} (h : ∀ j>i, x j=y j) (t : Nat) :
    frame x t i=(x i ^^ (y i ^^ frame y t i)) := by
  by_cases e : x i=y i
  · have a : ∀ j≥i, x j=y j := by
      intro j hi
      by_cases b : j=i
      · rwa [b]
      exact h j (by omega)
    simp [same a t i (Int.le_refl _),e]
  exact (show ∀ a b c d : Bool, a≠b → c≠d → c=(a ^^ (b ^^ d)) by decide)
    _ _ _ _ e (front (x:=x) (y:=y) (j:=i) ⟨e,h⟩ t).1

theorem observed.recover (z : Row) (t : Nat) :
    (Four.recover (observed z t)).apply=observed z t := by
  funext s
  let d := (⟨false,false,false,false⟩ : State)
  let b := (⟨s.d,false,false,false⟩ : State)
  let a := (⟨s.d,s.b,false,false⟩ : State)
  let c := (⟨s.d,s.b,s.a,false⟩ : State)
  have hd := toggle (x:=load z s) (y:=load z d) (i:=5)
    (by intro j hj; simp [load, show j≠5 by omega, show j≠4 by omega,
      show j≠1 by omega, show j≠0 by omega]) t
  have hb := toggle (x:=load z s) (y:=load z b) (i:=4)
    (by intro j hj; simp [load,b,show j≠4 by omega,show j≠1 by omega,show j≠0 by omega]) t
  have ha := toggle (x:=load z s) (y:=load z a) (i:=1)
    (by intro j hj; simp [load,a,show j≠1 by omega,show j≠0 by omega]) t
  have hc := toggle (x:=load z s) (y:=load z c) (i:=0)
    (by intro j hj; simp [load,c,show j≠0 by omega]) t
  simp only [Four.recover,observed,Program.apply,read,hd,hb,ha,hc]
  simp [load,d,b,a,c]

/-- There is exactly one 15-bit key for every possible observation
in this input/output layout. The rest of the row may be infinite. -/
theorem complete (z : Row) (t : Nat) :
    ∃ k : Key, act k=observed z t ∧ ∀ j, act j=observed z t → j=k := by
  let o := Four.recover (observed z t)
  have h := o.correct.trans (observed.recover z t)
  exact ⟨o.compile,h,fun _ e => distinct (e.trans h.symm)⟩

/-- A once-only observation on any such input family can be
turned into an autonomous, repeatable in-place operation. -/
theorem repeatable (z : Row) (t : Nat) :
    ∃ k : Key, ∀ s n,
      let x := seed k s
      let y := frame x (512*n)
      Ready y k (read y) ∧ read (frame x (512*(n+1)))=observed z t (read y) := by
  obtain ⟨k,eq,_⟩ := complete z t
  refine ⟨k,?_⟩
  intro s n
  dsimp only
  have h := (seed.ready k s).forever n
  rw [h.bits,Nat.mul_succ,add,h.next.bits,eq]
  exact ⟨h,rfl⟩

/-- Distinct keys require distinct settings of the 48 physical
program cells, regardless of the initial state. -/
theorem program_distinct {i j : Key} (ne : i≠j) :
    ∃ r : Nat, r<48 ∧ tail i r≠tail j r := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply distinct
  funext s
  have h : Ready (seed i s) j s := by
    intro r
    rw [seed.ready i s r]
    by_cases high : 54≤r
    · rw [layout.blank _ _ _ high,layout.blank _ _ _ high]
    by_cases mid : 6≤r
    · rw [show r=r-6+6 by omega,layout,layout]
      exact Classical.byContradiction (fun f => no ⟨r-6,by omega,f⟩)
    have low : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases low with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact ((seed.ready i s).next.bits).symm.trans h.next.bits

end Rule30.Rotor.Front.Pair.Compass.Four
