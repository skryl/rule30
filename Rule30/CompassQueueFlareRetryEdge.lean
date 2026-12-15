import Rule30.CompassQueueFlareRetryDecode

/-! The moving reader can be located using the rightmost one
in the current configuration. It has no stationary address. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Edge
open Watched.Control.Motion.Vault.Ray (walk)
open Fast (Top)
open Prefix (End)
open Center.Reverse (word short)
open Decode (seed lookup)

variable {x : Row} {r i : Int}

theorem later (g : End x r) (t : Nat) : End (run x t) (r+↑t) := by
  induction t with
  | zero => simpa [run] using g
  | succ t ih =>
    constructor
    · rw [run,Rule30.step,show r+↑(t+1:Nat)-1=r+↑t by omega,ih.1,
        ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro i hi
    rw [run,Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem unchanged (g : End x r) (h : i<r) : End (Copy.flip x i) r := by
  constructor
  · rw [Copy.flip,if_neg (by omega),g.1]
  intro j hj
  rw [Copy.flip,if_neg (by omega),g.2 _ hj]

variable (n : Nat) (a b : Bool)

theorem right : End (board n a b) (site n+36) := by
  constructor
  · rw [show site n+36=site n+↑(36:Nat) from rfl,top n a b 36]
    cases a <;> cases b <;> decide
  intro i hi
  rw [show i=site n+↑(i-site n).toNat by omega,top n a b (i-site n).toNat]
  have h : fuel a b<2^37 := by cases a <;> cases b <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem read (t : Nat) (h : End (run (board n a b) t) r) :
    lookup 512 (word (run (board n a b) t) (r-19) 20)=some (a,b) := by
  have e := h.unique (later (right n a b) t)
  have p : Top (board n a b) (site n+17) (seed a b) := (top n a b).higher 17
  have g : Top (run (board n a b) t) (r-19) (walk (seed a b) t) := by
    intro j
    rw [show r-19+↑j=site n+17+↑j+↑t by omega]
    exact p.run t j
  rw [←Decode.decode a b t]
  apply congrArg (lookup 512)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b' : j<20
  · rw [Center.word_bit _ _ b',g j]
  rw [←g j,h.2 _ (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def Flag (x : Row) := ∃ e : Int,End x e ∧ Tag.fires x (e-25)

theorem visible (h : End x r) (t : Nat) :
    Flag (run x t) ↔ Tag.fires (run x t) (r-25+↑t) := by
  have g := later h t
  rw [show r-25+↑t=r+↑t-25 by omega]
  refine ⟨?_,fun u => ⟨_,g,u⟩⟩
  rintro ⟨e,j,f⟩
  rw [j.unique g] at f
  exact f

theorem ordinary (t : Nat) : Flag (run (board n a b) t) ↔
    (a=true ∧ t%32=0) ∨ (a=false ∧ b=true ∧ t%1024=790) := by
  rw [visible (right n a b),show site n+36-25=site n+11 by omega,Tag.alarm]

theorem veto (t : Nat) :
    ¬Flag (run (edit n) t) ∧
    ¬Flag (run (Copy.flip (run (board n false true) 6) (site n+27)) t) ∧
    ¬Flag (run (Copy.flip (board n true false) (site n+32)) t) := by
  rw [edit,visible (unchanged (later (right n false true) 790)
    (i:=pin n) (by unfold pin;omega)),visible (unchanged (later (right n false true) 6)
    (i:=site n+27) (by omega)),visible (unchanged (right n true false) (i:=site n+32) (by omega)),
    show site n+36+↑(790:Nat)-25=site n+11+790 by omega,
    show site n+36+↑(6:Nat)-25=site n+11+6 by omega,show site n+36-25=site n+11 by omega]
  exact ⟨Tag.lastVeto n t,Tag.writerVeto n t,Tag.firstVeto n t⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Edge
