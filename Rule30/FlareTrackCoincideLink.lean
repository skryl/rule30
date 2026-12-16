import Rule30.FlareTrackCoincideGate

/-! Independent lines feed a recurrent physical coincidence detector. No input changes after installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

/-- The three lines can be checked independently. Only require copies
while every frame so far starts with an armed station. -/
def openAt (x : Row) (m i : Nat) := ∀ j≤i,Armed (run x (11*j)) m

def line (x : Row) (m : Nat) (pin : Row → Nat → Bool) (source : Nat → Prop) :=
  ∀ i,openAt x m i → (pin (run x (11*i)) m=true ↔ source i)

def connected (x : Row) (m : Nat) (a b c : Nat → Prop) :=
  Armed x m ∧ line x m left a ∧ line x m middle b ∧ line x m right c

variable {a d c : Nat → Prop}

theorem agree (h : connected x m a d c) (o : openAt x m i) :
    high (run x (11*i)) m ↔ a i ∧ d i ∧ c i := by
  rw [high,h.2.1 i o,h.2.2.1 i o,h.2.2.2 i o]

theorem active (h : connected x m a d c) (b : ∀j<i,¬(a j ∧ d j ∧ c j)) :
    openAt x m i := by
  induction i with
  | zero =>
    intro j hj
    rw [show j=0 by omega,Nat.mul_zero,run]
    exact h.1
  | succ i ih =>
    have g := ih (fun j w => b j (by omega))
    intro j hj
    by_cases e : j≤i
    · exact g j e
    rw [show j=i+1 by omega,Nat.mul_succ,run_add]
    exact reset (g i (by omega)) (mt (agree h g).mp (b i (by omega)))

theorem clear (h : connected x m a d c) (b : ∀j<i,¬(a j ∧ d j ∧ c j))
    (l : t<11*i) : ¬lit (run x t) := by
  have g := active h b (t/11) (by omega)
  have f := quiet g (t:=t%11) (by omega)
  rwa [←run_add,show 11*(t/11)+t%11=t by omega] at f

theorem alarmAt (h : connected x m a d c) (b : ∀j<i,¬(a j ∧ d j ∧ c j))
    (r : a i ∧ d i ∧ c i) : first x (11*i+249+286*m) := by
  have g := active h b
  rw [Nat.add_assoc]
  exact (commit (g i (by omega)) ((agree h g).mpr r)).shift (fun t l => clear h b l)

theorem fires (h : connected x m a d c) : rings x ↔ ∃i,a i ∧ d i ∧ c i := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro f
    exact clear (i:=t+1) (t:=t) h (fun i _ e => f ⟨i,e⟩) (by omega) g
  rintro ⟨i,g⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : ∃j,j<i ∧ a j ∧ d j ∧ c j
    · obtain ⟨j,q,r⟩ := b;exact ih j q r
    exact (alarmAt h (fun j u v => b ⟨j,u,v⟩) g).rings

theorem Armed.west (h : Armed x m) : Flare.Armed x (site 0) := by
  have b : ∀ i : Int,i<13 → x i=bit (38+i) := by
    intro i hi
    rw [h.1 i (by unfold siteAt;omega)]
    exact same (by unfold siteAt;omega)
  rw [show site 0=9 by decide]
  refine ⟨fun i hi => ?_,?_⟩
  · rw [b i (by omega),show 47+(i-9)=38+i by omega]
  rw [word,word,word,word,word,b _ (by omega),b _ (by omega),b _ (by omega),b _ (by omega)]
  decide

theorem reports (h : connected x m a d c) : Column.detects x ↔ ∃i,a i ∧ d i ∧ c i :=
  (Column.equivalence h.1.west).trans (fires h)

theorem heartbeat (h : connected x m a d c) :
    Column.Heartbeat.intact x ↔ ¬∃i,a i ∧ d i ∧ c i := by
  rw [Column.Heartbeat.exact_clock h.1.west,fires h]

theorem timed (h : connected x m a d c) (b : ∀j<i,¬(a j ∧ d j ∧ c j))
    (r : a i ∧ d i ∧ c i) :
    Column.initialPair x (11*i+247+286*m) ∧ Column.Heartbeat.breaks x (11*i+248+286*m) := by
  have e := alarmAt h b r
  exact ⟨(Column.time h.1.west).mpr (by rwa [show 11*i+247+286*m+2=11*i+249+286*m by omega]),
    Column.Heartbeat.missing h.1.west (by rwa [show 11*i+248+286*m+1=11*i+249+286*m by omega])⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
