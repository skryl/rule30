import Rule30.QueueVetoGeneratedBase

/-! Rewind the quiet target only. Changing the input can affect
at most fifteen consecutive initial cells. The rest of the row,
including both exteriors, is shared. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)

def plate : Row := fun i =>
  if i≤31 then Coupler.install 0 b i else run anchor (delay k) i

def standby := Edge.rewind (plate k true) (↑(delay k)) (date k)

def start : Row := fun i =>
  if b=false ∧ ray k-14≤i ∧ i≤ray k then frame (plate k false) 7 (i+↑(date k))
  else standby k i

def west : Int := 0-41*↑(date k)

theorem panel : Coupler.Panel (plate k b) 0 :=
  (Coupler.panel 0 b).free (fun i l => by rw [plate,if_pos (by omega)])

theorem polarity : plate k b 31=b := by
  rw [plate,if_pos (by decide)]
  exact Coupler.contact 0 b

theorem samePlate (i : Int) (l : i≠31) : plate k false i=plate k true i := by
  by_cases g : i>31
  · rw [plate,plate,if_neg (by omega),if_neg (by omega)]
  by_cases h : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0-↑j := ⟨(-i).toNat,by omega⟩
    rw [(panel k false).1,(panel k true).1]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0+1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [←(panel k false).2 j (by omega),←(panel k true).2 j (by omega)]

theorem stopped (i : Int) (l : ↑(delay k)<i) : plate k b i=false := by
  rw [plate,if_neg (by unfold delay at l;omega)]
  have a : ∀ t : Nat, ∀ j : Int, ↑t<j → run anchor t j=false := by
    intro t
    induction t with
    | zero => exact empty
    | succ t ih =>
      intro j hj
      rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  exact a _ _ l

theorem restored : run (standby k) (date k)=plate k true :=
  (Edge.restored (stopped k true) _).1

private theorem zero {x : Row} {h : Int} (a : ∀ i>h,x i=false)
    (n : Nat) (i : Int) (l : h-↑n<i) : Edge.rewind x h n i=false :=
  (Edge.restored a n).2 0 (Nat.zero_le _) i (by omega)

theorem bounded (i : Int) (l : roof k<i) : standby k i=false :=
  zero (stopped k true) (date k) i (by have := summit k;omega)

theorem upper (i : Int) (l : ray k<i) : start k b i=standby k i := by
  rw [start,if_neg (by omega)]

theorem support (i : Int) (l : roof k<i) : start k b i=false := by
  rw [upper k b _ (by have := strict k;omega),bounded k _ l]

theorem size : Edge.Finite (start k b) := ⟨_,support k b⟩

theorem left : Lower (start k b) (west k) 4 := by
  have q : Lower (run (standby k) (date k)) 0 4 := by rw [restored];exact (panel k true).1
  intro i
  rw [start,if_neg (by unfold west ray;omega)]
  exact Copper.rewound q i

theorem unchanged (i : Int) (l : i<ray k-14 ∨ ray k<i) :
    start k false i=start k true i := by
  rw [start,start,if_neg (by omega),if_neg (by simp)]

theorem idle : start k true=standby k := by funext i;simp [start]

theorem atEntry (i : Int) (l : ref.tap (rank k)<i) :
    run (start k b) (entry k) i=anchor i := by
  have e : ∀ j≥i, frame (run (start k b) (entry k)) (delay k) j=frame anchor (delay k) j := by
    intro j hj
    rw [frame,←run_add,sum,show j+↑(delay k)=j-↑(entry k)+↑(date k) by have := sum k;omega]
    have q : ray k<j-↑(entry k) := by rw [position] at l;omega
    change frame (start k b) (date k) (j-↑(entry k))=_
    rw [Ruler.same (a:=ray k+1) (fun j hj => upper k b j (by omega)) _ _ (by omega),
      frame,restored,plate,if_neg (by unfold ray at q;omega),frame,
      show j-↑(entry k)+↑(date k)=j+↑(delay k) by have := sum k;omega]
  exact Edge.previous ((size k b).run _) ⟨0,empty⟩ e i (by omega)

end Rule30.QueueVeto.Generated
