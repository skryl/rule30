import Rule30.WatchHeadRelayMarked

/-!
Obtain an arbitrary number of increasing tap offsets in the same
residue class modulo sixty. Their crossings are thirty ticks apart
or multiples thereof. Only the requested number enters the search.
-/
namespace Rule30.HeadRelay
open Counter (tap)

def capacity (m : Nat) := 60*m
def color (i : Nat) := tap i%60
def bucket (m r : Nat) := (List.range (capacity m)).filter (fun i => color i==r)
def many (m r : Nat) := decide (m≤(bucket m r).length)
def socket (m : Nat) := ((List.range 60).find? (many m)).getD 0
def lane (m : Nat) := bucket m (socket m)
def slot (m i : Nat) := ((lane m)[i]?).getD 0
def delay (m i : Nat) := (tap (slot m i)-tap (slot m 0))/2

theorem partition (l : List Nat) (r : Nat) :
    (l.filter (fun i => decide (color i<r+1))).length=
      (l.filter (fun i => decide (color i<r))).length+
      (l.filter (fun i => color i==r)).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    rcases Nat.lt_trichotomy (color i) r with a|a|a
    · rw [if_pos (decide_eq_true (by omega)),if_pos (decide_eq_true a),
        if_neg (by simp;omega),List.length_cons,List.length_cons,ih];omega
    · rw [if_pos (decide_eq_true (by omega)),if_neg (by simp;omega),
        if_pos (by simp [a]),List.length_cons,List.length_cons,ih];omega
    rw [if_neg (by simp;omega),if_neg (by simp;omega),if_neg (by simp;omega)]
    exact ih

theorem pigeonhole (m : Nat) : ∃ r,r<60 ∧ m≤(bucket m r).length := by
  by_cases z : m=0
  · exact ⟨0,by decide,by omega⟩
  apply Classical.byContradiction
  intro g
  let l := List.range (capacity m)
  have upper (r : Nat) (a : r≤60) :
      (l.filter (fun i => decide (color i<r))).length≤r*(m-1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have u := ih (by omega)
      have h : (l.filter (fun i => color i==r)).length<m :=
        Nat.lt_of_not_ge fun b => g ⟨r,a,b⟩
      rw [partition,Nat.succ_mul];omega
  have h := upper 60 (Nat.le_refl _)
  have e : l.filter (fun i => decide (color i<60))=l := by
    apply List.filter_eq_self.mpr
    intro i _
    exact decide_eq_true (Nat.mod_lt _ (by decide))
  rw [e,show l.length=60*m by simp [l,capacity]] at h
  omega

theorem supplied (m : Nat) : m≤(lane m).length := by
  have h : ((List.range 60).find? (many m)).isSome=true := by
    obtain ⟨r,a,l⟩ := pigeonhole m
    exact List.find?_isSome.mpr ⟨r,List.mem_range.mpr a,decide_eq_true l⟩
  rw [lane,socket]
  cases e : (List.range 60).find? (many m) with
  | none => rw [e] at h;contradiction
  | some r =>
    have b := List.find?_some e
    rw [many,decide_eq_true_iff] at b
    exact b

theorem atSlot {m i : Nat} (a : i<m) :
    slot m i=(lane m)[i]'(Nat.lt_of_lt_of_le a (supplied m)) := by
  rw [slot,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le a (supplied m))];rfl

theorem selected {m i : Nat} (a : i<m) :
    slot m i<capacity m ∧ tap (slot m i)%60=socket m := by
  have h : slot m i∈lane m := by rw [atSlot a];apply List.getElem_mem
  simp only [lane,bucket,List.mem_filter,List.mem_range,beq_iff_eq,color] at h
  exact h

theorem ordered {m i j : Nat} (h : i<j) (a : j<m) : slot m i<slot m j := by
  have l : (lane m).Pairwise (·<·) := List.pairwise_lt_range.filter _
  rw [atSlot (Nat.lt_trans h a),atSlot a]
  exact List.pairwise_iff_getElem.mp l i j _ _ h

theorem start (m : Nat) : delay m 0=0 := by simp [delay]

theorem mark {m i : Nat} (a : i<m) :
    tap (slot m i)=tap (slot m 0)+2*delay m i ∧ delay m i%30=0 := by
  have f := (selected a).2
  have g := (selected (Nat.lt_of_le_of_lt (Nat.zero_le i) a)).2
  have e : tap (slot m 0)≤tap (slot m i) := by
    by_cases z : i=0
    · rw [z];exact Nat.le_refl _
    exact Nat.le_of_lt (Counter.increasing (ordered (by omega) a))
  unfold delay
  omega

theorem later {m i j : Nat} (h : i<j) (a : j<m) : delay m i<delay m j := by
  have e := Counter.increasing (ordered h a)
  rw [(mark a).1,(mark (Nat.lt_trans h a)).1] at e
  omega

theorem previous {m i : Nat} (a : i<m) :
    delay m i<HeadBeacon.half (capacity m) := by
  have e := Fanout.tap_lt (selected a).1
  have h := HeadBeacon.space (capacity m)
  unfold HeadBeacon.gap at h
  unfold delay
  omega

end Rule30.HeadRelay
