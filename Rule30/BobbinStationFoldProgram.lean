import Rule30.BobbinStationFoldDeck

/-!
A fixed 23-command startup reads two independent bits. The first
watch tests their conjunction. Each following record updates and tests
the accumulated OR. No other tick can trigger the detector.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Stream (wire)
open Flight (Blank)
open Array (read store depth moment)
open Motion (Tape)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def code (s : List Bool) := initialOps++(cell true true++deck s)
def row (s : List Bool) (p q : Bool) : Row := fun i =>
  if i≤0 then program (code s) (-i).toNat else Bank.row [] p q i

def hit (s : List Bool) (p q : Bool) (t : Nat) :=
  (t=6256 ∧ (p && q)=true) ∨ (7616≤t ∧ active s (p && q) (t-7616))

variable (s : List Bool) (p q : Bool)

theorem entry : Input (row s p q) (program (code s)) true := by
  have h := (Bank.initial [] p q).1
  apply make
  · intro i
    rw [row,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]
  · rw [row,if_neg (by decide)]
    exact h.data
  intro j lo hi
  rw [row,if_neg (by omega),show j=1+↑(j-1).toNat by omega,
    h.digits (by omega),if_neg (by omega)]

theorem begin :
    Input (row s p q) (wire initialOps (wire (cell true true) (program (deck s)))) true := by
  have h := entry s p q
  rw [program,code,Stream.linked,Stream.linked] at h
  exact h

theorem blank : Blank (row s p q) 62 := by
  intro i hi
  rw [row,if_neg (by omega)]
  exact Bank.blank [] p q i hi

theorem edge (i : Int) (lo : -33≤i) : row s p q i=Home.row p q i := by
  rw [←Bank.edge [] p q _ lo]
  by_cases h : i≤0
  · have a := begin s p q
    have b := Bank.beginning [] p q
    have f : initialOps=.imply::initialOps.drop 1 := by decide +kernel
    rw [f,Stream.wire] at a b
    have w := (a.signal (i+33).toNat (by omega)).symm.trans
      (b.signal (i+33).toNat (by omega))
    rwa [show (-33:Int)+↑(i+33).toNat=i by omega] at w
  rw [row,if_neg h]

theorem shared (t : Nat) (lt : t≤6256) :
    Same (run (row s p q) t) (run (Bank.row [] p q) t) := by
  apply earlier (begin s p q) (Bank.beginning [] p q) _ _ (by rw [priorCount];exact lt)
  intro i hi
  rw [row,if_neg (by omega)]

theorem raw :
    let x := row s p q
    run x 8 1=p ∧ run x 552 1=q ∧ run x 1088 1081=p ∧
    run x 1088 537=q ∧ run x 5992 1=Pair.nand p q := by
  obtain ⟨a,b,c,d,e⟩ := start [] p q
  exact ⟨(shared s p q _ (by decide) _ (by decide)).trans a,
    (shared s p q _ (by decide) _ (by decide)).trans b,
    (shared s p q _ (by decide) _ (by decide)).trans c,
    (shared s p q _ (by decide) _ (by decide)).trans d,
    (shared s p q _ (by decide) _ (by decide)).trans e⟩

theorem first :
    Input (run (row s p q) 6256) (wire (cell true true) (program (deck s))) (Pair.nand p q) := by
  obtain ⟨b,h⟩ := Stream.passage (begin s p q)
  rw [priorCount] at h
  have e := h.data
  rw [shared s p q _ (by decide) _ (by decide),(linked [] p q).data] at e
  rw [←Bool.not_inj e] at h
  exact h

theorem loaded :
    Input (run (row s p q) 7616) (program (deck s)) (p && q) := by
  have h := (path (first s p q)).2.2.2.2.2
  rw [←run_add] at h
  simpa [answer,Pair.nand] using h

theorem selected (u : List Bool) (d : Bool) :
    Input (run (row (u++d::s) p q) (read u.length))
      (wire (cell false d) (program (deck s))) (state (p && q) u) := by
  rw [Array.read,run_add]
  exact select u (loaded (u++d::s) p q)

private theorem before {x : Row} {a : Bool} {o : Op} {v : Tape} {l : List Op}
    (h : Input x (wire l (controller o v)) a) (ok : Op.invert∉l) (t : Nat) (lt : t<l.length*272) :
    ¬detector.fires (run x t) := by
  induction l generalizing x t a with
  | nil => simp at lt
  | cons r l ih =>
    rw [wire] at h
    rw [List.length_cons,Nat.succ_mul] at lt
    by_cases b : t<272
    · intro z
      cases l with
      | nil => exact ok (by simp [((interval (r:=o) h t b).mp z).2.1])
      | cons j l => exact ok (by simp [((interval (r:=j) h t b).mp z).2.1])
    rw [show t=272+(t-272) by omega,run_add]
    exact ih h.round (fun e => ok (List.mem_cons_of_mem _ e)) _ (by omega)

theorem ordinary (t : Nat) : detector.fires (run (row s p q) t) ↔ hit s p q t := by
  rw [hit]
  by_cases a : t<6256
  · have h := begin s p q
    rw [cell,Stream.wire] at h
    refine iff_of_false (before h (by decide +kernel) t (by rw [priorCount];exact a)) ?_
    omega
  by_cases b : t<7616
  · obtain ⟨o,v,no,e⟩ := head s
    have h := first s p q
    rw [e] at h
    rw [show t=6256+(t-6256) by omega,run_add,checks h no _ (by omega)]
    simp only [flag,Pair.nand,show (!(p && q))=false ↔ (p && q)=true by simp, Bool.or_true,
      show ¬7616≤6256+(t-6256) by omega, false_and,true_and,or_false,and_true,
      Bool.true_eq_false,and_false,
      show (t-6256=0)=(6256+(t-6256)=6256) by apply propext;omega]
  rw [show t=7616+(t-7616) by omega,run_add,schedule (loaded s p q)]
  simp [Nat.add_sub_cancel_left,show 7616+(t-7616)≠6256 by omega]

end Rule30.Quad.Command.BobbinStation.Bank.Fold
