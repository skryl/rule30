import Rule30.WatchHeadTwinPulse

/-! Both commands on the two-bit input are actual raw Queue moves.
Tap 7 distinguishes the first appended one from a hypothetical zero.
It is the same moving ray on all three positive branches. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin

theorem first (p : Key) :
    (clock p).RawMove (Fast.shape prog) ((clock p).row 0) (firstStep p) ∧
    (clock p).State (CTS.next (source p)) (firstStep p) := by
  have u := ((clock p).rawMove (loaded p) (n:=0) (j:=0) (b:=p.1) (w:=[p.2])
    rfl (firstStep p)).mpr (by rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl)
  exact ⟨u,by simpa only [Nat.zero_add] using (((clock p).rawTransition (loaded p)
    ((clock p).start (p:=prog) (w:=input p) rfl)).2 _ u).2⟩

theorem second (p : Key) :
    (clock p).RawMove (Fast.shape prog) ((clock p).row (firstStep p))
      (endStep p-firstStep p) ∧
    (clock p).State (CTS.next (CTS.next (source p))) (endStep p) := by
  have u := ((clock p).rawMove (loaded p) (n:=firstStep p) (j:=3)
    (b:=p.2) (w:=if p.1 then [true] else [])
    (by rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl) (endStep p-firstStep p)).mpr
    (by rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl)
  have z := (((clock p).rawTransition (loaded p) (first p).2).2 _ u).2
  rw [Nat.add_sub_of_le (show firstStep p≤endStep p by
      rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide)] at z
  exact ⟨u,z⟩

theorem launchMark (p : Key) :
    ((clock p).Mark 5 2 ((clock p).row (endStep p)) ↔ yes p=true) ∧
    4*endStep p<stamp p := by
  refine ⟨((clock p).mark (p:=goal) (second p).2).symm.trans (produced p).2,?_⟩
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide

def address (p : Key) := if p.1 then 3 else 6
def kept (p : Key) := if p.1 then [p.2] else []
def age (p : Key) := write p/4

set_option maxRecDepth 9000 in
theorem firstWrite (p : Key) (h : yes p=true) :
    (clock p).E+age p=launch (address p) (kept p++[true]) ∧
    (clock p).E+(age p-128)=launch (address p) (kept p++[false]) ∧
    Rightmost ((clock p).row (age p)) ((clock p).row (age p-128)) 48 ∧
    run (start p) (write p) (48+↑(write p))=true := by
  have l : 128≤age p := by rcases p with ⟨a,b⟩; cases a <;> decide +revert
  have d := (clock p).front (age p-128) 7
  rw [tap,show age p-128+2^7=age p by omega] at d
  refine ⟨?_,?_,d,?_⟩
  · rcases p with ⟨a,b⟩;cases a <;> cases b <;> first | contradiction | rfl
  · rcases p with ⟨a,b⟩;cases a <;> cases b <;> first | contradiction | rfl
  have e := (top p).run (write p) 0
  rw [Int.natCast_zero,Int.add_zero,Ruler.frame] at e
  rw [e]
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  · contradiction
  all_goals decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
