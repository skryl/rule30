import Rule30.TagRelayApexTable
import Rule30.TagRelayApexLaunch
import Rule30.TagRelayTransit

/-! From all sixteen unpadded Holly phases to distinct arrival
times on one eastbound lane. The west is free beyond the receiver
cut. Only the original phase word is needed on the east. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rotor.Front.Pair.Compass (Aligned stock bit)
open Transit (Sent Contact)
open Ruler (frame)
open Fir (view)

set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

def plan : Transit.Plan Nibble where
  phase := 90
  base := 1500
  origin := -1736
  margin := 148
  offset := delay
  start := tick
  place := gap
  extra := extra
  geometry := by decide +kernel
  aligned := by unfold Aligned;decide +kernel
  center := by decide

theorem distinct (i j : Nibble) : delay i=delay j ↔ i=j := by decide +revert +kernel

theorem range (i : Nibble) : delay i≤27 := by decide +revert +kernel

theorem samePulse (i : Nibble) : pulse i=shot i := by decide +revert +kernel

def Corridor (x : Row) (n : Nat) (i : Nibble) :=
  148≤n ∧ (∀j,plan.rail n-2≤j → j<0 → x j=west j) ∧ Strip x 0 400 (pulse i)

def point (x : Row) (n k : Nat) :=
  run x (2162+10*n+9*k) (↑n-881+11*↑k)

variable {x y : Row} {i j : Nibble} {n k : Nat}

theorem Trigger.entered (h : Trigger x i) : Transit.Entered plan x i := by
  have a := plan.aligned i
  change Aligned .right (90+tick i) (gap i-3) at a
  refine ⟨?_,a,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro j l
    rw [h.1 _ (by omega),west,if_pos l]
    rfl
  · intro r l
    change r<5 at l
    change frame x (tick i) (gap i-3+r)=_
    rw [h.edge _ (by omega),stock,bit.same (j:=90+r)
      (by unfold Aligned at a;change _=90 at a;omega)]
    simp only [show gap i-3+r=gap i ↔ r=3 by omega]
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro j l
  change j<gap i-3 at l
  change frame x (tick i) j=_
  rw [h.edge _ (by omega),if_neg (by omega),Bool.false_and,Bool.xor_false]
  rfl

theorem loaded (a : Ready x (load y) i) (l : 148≤n)
    (v : ∀j,plan.rail n-2≤j → j<0 → y j=west j) : Corridor (start x) n i :=
  ⟨l,fun j p q => ((launch a).1 j q).trans (v j p q),(launch a).2⟩

theorem Corridor.sent (h : Corridor x n i) : Sent plan x n i := by
  let y : Row := fun j => if j<0 then west j else x j
  have g : Trigger y i := by
    refine ⟨fun j l => if_pos l,?_⟩
    intro k l
    rw [←samePulse,←h.2.2 _ l]
    simp [y,show ¬(k:Int)<0 by omega]
  refine ⟨h.1,y,g.entered,?_⟩
  intro j u
  unfold y
  split
  · exact h.2.1 _ u ‹_›
  rfl

theorem Corridor.delivered (h : Corridor x n i) (w : Nat) :
    Contact (plan.port x n w) w (delay i) := h.sent.contact w

theorem Corridor.first (h : Corridor (start x) n i) (k : Nat) (l : k≤delay i) :
    point x n k=decide (k<delay i) := by
  have z := h.sent.first k l
  change frame (start x) (1500+10*n+9*k) (-1736-9*↑n+2*↑k)=decide (k<delay i) at z
  rw [frame,start,Fir.view_run,←run_add,view] at z
  rw [point,←z]
  congr 1 <;> omega

theorem Corridor.unique (h : Corridor (start x) n i) :
    (point x n k=false ∧ ∀r<k,point x n r=true) ↔ k=delay i := by
  constructor
  · rintro ⟨a,b⟩
    by_cases l : k≤delay i
    · rw [h.first _ l,decide_eq_false_iff_not] at a
      omega
    have z := b (delay i) (by omega)
    simp [h.first _ (Nat.le_refl (delay i))] at z
  intro e
  subst k
  constructor
  · simp [h.first _ (Nat.le_refl (delay i))]
  intro r l
  exact (h.first r (by omega)).trans (decide_eq_true l)

theorem different (p : Corridor (start x) n i) (q : Corridor (start y) n j)
    (l : i≠j) : ∃k≤27,point x n k≠point y n k := by
  have a := range i
  have b := range j
  have c : delay i≠delay j := fun u => l ((distinct _ _).mp u)
  refine ⟨min (delay i) (delay j),by omega,?_⟩
  rw [p.first _ (by omega),q.first _ (by omega)]
  simp only [ne_eq,decide_eq_decide]
  omega

end Rule30.TagRelay.Apex
