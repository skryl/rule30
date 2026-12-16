import Rule30.ForwardLoomBobbinLocalPlates

/-! A uniform obstruction on the two active clocks. The bound does
not depend on the payload length, the counter values or the number
of independent counters. These are finite hypotheses on the insert
and whole-state equalities on the actual residue FIFO. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
open Action (act rep)
open Ring (Pair Bank)
set_option Elab.async false

def pair (c : Pair) : Tape :=
  lit 0 c.2 ++ row 0 ++ (lit 3 (!c.1) ++ rep (lit 3 c.2) 509) ++
    row 3 ++ (row 2 ++ row 1) ++ (lit 0 c.1 ++ rep (lit 0 (!c.2)) 510)

def clock (w : Bank) := w.flatMap pair ++ ((row 0 ++ row 3) ++ row 2)

theorem image (w : Bank) : children (clock w)=Counter.page 0 w := by
  have j (u v : Tape) : children (u++v)=children u++children v := List.flatMap_append
  have h (c : Pair) : children (pair c)=Counter.cell 0 false c := by
    simp only [pair,j,bankImage,litImage]
    rfl
  have r (v : Bank) : children (v.flatMap pair)=Counter.body 0 false v := by
    induction v with
    | nil => rfl
    | cons c v ih =>
      rw [List.flatMap_cons,j,h,ih]
      rfl
  rw [clock,j,r,j,j]
  rfl

theorem pairBlock (c : Pair) : Block 624 (phases 0) (phases 0) (pair c) := by
  let u := (pulseBlock 0 c.2).join (plateBlock 0)
  let v := (pulseBlock 3 (!c.1)).join (bankBlock 3 c.2 509)
  let z := (plateBlock 2).join (plateBlock 1)
  let t := (pulseBlock 0 c.1).join (bankBlock 0 (!c.2) 510)
  exact ((((u.join v).join (plateBlock 3)).join z).join t)

theorem counterBlock (w : Bank) : Block 624 (phases 0) (phases 1) (clock w) := by
  induction w with
  | nil => exact ((plateBlock 0).join (plateBlock 3)).join (plateBlock 2)
  | cons c w ih =>
    rw [clock,List.flatMap_cons,List.append_assoc]
    exact (pairBlock c).join ih

theorem counter (w : Bank) {x y z : Tape} (e : x++y=clock w)
    (h : Held (act x (rep [0,4,2,0] 628)) z) :
    turns ⟨0,x++z++y⟩ 2512=turns ⟨0,x++z++y⟩ 2508 :=
  (counterBlock w).period (p:=0) rfl e h

theorem rotorBlock : Block 30 rotorPhases [1,4,4,2,1,1,3] Rotor.cut.ones := by
  obtain ⟨e,r,s⟩ := rotorCheck
  rw [Counter.Exit.trace_eq] at r
  rw [down_eq] at s
  exact block (carrier s e) r (Nat.le_refl _)

theorem rotor {x y z : Tape} (e : x++y=Rotor.cut.ones)
    (h : Held (act x (rep rotorPhases 34)) z) :
    turns ⟨3,x++z++y⟩ 238=turns ⟨3,x++z++y⟩ 231 :=
  rotorBlock.period (p:=3) rfl e h

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
