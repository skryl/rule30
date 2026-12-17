import Rule30.BobbinStationArrayLane

/-!
A fixed 23-command startup reads two independent bits. The first
watch tests their conjunction. Each following watch tests a separate
input symbol. No other tick can trigger the detector.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Stream (wire)
open Flight (Blank)
open Motion (Tape)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def code (s : List Bool) := initialOps++(cell true++deck s)
def row (s : List Bool) (p q : Bool) : Row := fun i =>
  if i≤0 then program (code s) (-i).toNat else Bank.row [] p q i

def read (i : Nat) := 7616+moment i
def store (s : List Bool) := read s.length
def depth (s : List Bool) := 335+store s

def hit (s : List Bool) (p q : Bool) (t : Nat) :=
  (t=6256 ∧ (p && q)=true) ∨ ∃ i, s[i]?=some true ∧ t=read i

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
    Input (row s p q) (wire initialOps (wire (cell true) (program (deck s)))) true := by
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
    Input (run (row s p q) 6256) (wire (cell true) (program (deck s))) (Pair.nand p q) := by
  obtain ⟨b,h⟩ := Stream.passage (begin s p q)
  rw [priorCount] at h
  have e := h.data
  rw [shared s p q _ (by decide) _ (by decide),(linked [] p q).data] at e
  rw [←Bool.not_inj e] at h
  exact h

theorem loaded :
    Input (run (row s p q) 7616) (program (deck s)) false := by
  have h := next (first s p q)
  rw [←run_add] at h
  exact h

theorem selected (u : List Bool) (d : Bool) :
    Input (run (row (u++d::s) p q) (read u.length)) (wire (cell d) (program (deck s))) false := by
  rw [read,run_add]
  exact select u (loaded (u++d::s) p q)

private theorem before {x : Row} {a : Bool} {o : Op} {v : Tape} {l : List Op}
    (h : Input x (wire l (controller o v)) a) (ok : Op.erase∉l) (t : Nat) (lt : t<l.length*272) :
    ¬detector.fires (run x t) := by
  induction l generalizing x t a with
  | nil => simp at lt
  | cons r l ih =>
    rw [wire] at h
    rw [List.length_cons,Nat.succ_mul] at lt
    by_cases b : t<272
    · intro z
      have w := implies z
      by_cases e : t=0
      · rw [e,run,Pair.detector,h.watch] at w
        exact ok (by simp [w.1])
      cases l with
      | nil => exact Bank.gap (r:=o) h (by omega) b w
      | cons r l => exact Bank.gap (r:=r) h (by omega) b w
    rw [show t=272+(t-272) by omega,run_add]
    exact ih h.round (fun e => ok (List.mem_cons_of_mem _ e)) _ (by omega)

theorem ordinary (t : Nat) : detector.fires (run (row s p q) t) ↔ hit s p q t := by
  rw [hit]
  by_cases a : t<6256
  · have h := begin s p q
    rw [cell,Stream.wire] at h
    refine iff_of_false (before h (by decide +kernel) t (by rw [priorCount];exact a)) ?_
    rintro (e|⟨i,_,e⟩)
    · omega
    unfold read at e
    omega
  by_cases b : t<7616
  · obtain ⟨o,v,e⟩ := head s
    have h := first s p q
    rw [e] at h
    rw [show t=6256+(t-6256) by omega,run_add,watch h _ (by omega)]
    have l : Pair.nand p q=false ↔ (p && q)=true := by simp [Pair.nand]
    rw [l]
    constructor
    · exact fun w => Or.inl ⟨by omega,w.2.1⟩
    rintro (w|⟨i,_,z⟩)
    · exact ⟨by omega,w.2,rfl⟩
    unfold read at z
    omega
  rw [show t=7616+(t-7616) by omega,run_add,schedule (loaded s p q)]
  constructor
  · rintro ⟨i,w,e⟩
    exact Or.inr ⟨i,w,by unfold read;omega⟩
  rintro (e|⟨i,w,e⟩)
  · omega
  exact ⟨i,w,by unfold read at e;omega⟩

end Rule30.Quad.Command.BobbinStation.Bank.Array
