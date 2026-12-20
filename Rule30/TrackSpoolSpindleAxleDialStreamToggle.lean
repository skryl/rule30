import Rule30.TrackSpoolSpindleAxleDialStreamEdit

/-!
A free running one-bit controller. Every record is identical. The
incoming register changes the stored operand, and the stored result
controls the next write. One changed write reverses all future writes
on the very same unbounded bank, including every later return.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Stream
open Bank (Entry Boot eval act)
open Ruler (frame)
set_option maxHeartbeats 1650000
set_option maxRecDepth 6800

def rotor : Schedule := fun _ => (6,true)
def high (b : Bool) (i : Nat) := b ^^ decide (i%2=1)
def lit (x : Row) (j : Int) (b : Bool) :=
  Bank.raw x j=b ∧ x (datum j)=true ∧ frame x 816 (datum j)=true ∧
  frame x 821 (datum j)=(!b) ∧ Bank.raw (frame x 1752) (move j)=(!b)
def oscillates (x : Row) (j : Int) (L : Nat) (b : Bool) :=
  ∀k,lit (frame x (period L (move j)*k)) j b

variable {T i n L : Nat} {x : Row} {b : Bool}

theorem phase (b : Bool) (i : Nat) : high b (i+1)=(!high b i) := by
  have e : decide ((i+1)%2=1)=(!decide (i%2=1)) := Bool.eq_iff_iff.mpr (by simp;omega)
  rw [high,e,high]
  cases b <;> simp

theorem valueAt (b : Bool) (i : Nat) : value rotor b i=high b i := by
  induction i with
  | zero => cases b <;> rfl
  | succ i ih =>
    rw [step,phase,ih]
    cases high b i <;> simp only [rotor] <;> decide

theorem changedAt (b : Bool) (l : n<i) :
    alternate rotor b n i=(!high b i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : n=i
    · subst n
      rw [alternate,List.drop_eq_nil_of_le (by rw [sizeTake];omega),Bank.eval,following,valueAt,phase]
      cases high b i <;> simp only [rotor] <;> decide
    obtain ⟨r,e⟩ := split rotor (show n<i by omega)
    have rm : (take rotor i).drop (n+1)=r := by
      rw [e,show n+1=(take rotor n++[rotor n]).length by simp [sizeTake],
        show take rotor n++rotor n::r=(take rotor n++[rotor n])++r by simp,List.drop_left]
    have v : (take rotor (i+1)).drop (n+1)=r++[rotor i] := by
      rw [stepTake,e,show n+1=(take rotor n++[rotor n]).length by simp [sizeTake],
        show take rotor n++rotor n::r=(take rotor n++[rotor n])++r by simp,
        List.append_assoc,List.drop_left]
    have p := ih (by omega)
    rw [alternate,rm] at p
    rw [alternate,v,Bank.append,p,phase]
    cases high b i <;> simp only [rotor] <;> decide

theorem active {j : Int} (h : Visits x j L (6,true) b) : oscillates x j L b := by
  intro k
  obtain ⟨a,⟨d,c,e⟩,r⟩ := h k
  refine ⟨a,d,c,e.trans ?_,r.trans ?_⟩ <;> cases b <;> rfl

def Forever (x : Row) (T L : Nat) (b : Bool) :=
  (∀i,i<register T → x (i-2644)=x i) ∧
  (∀i,let j := atRecord T i
      x (datum j)=true ∧ oscillates (frame x (dateAt T i)) j L (high b i)) ∧
  ∀n,Changed x T L rotor b n ∧ ∀i,n<i →
    oscillates (frame (altered x T n) (dateAt T i-epoch T n)) (atRecord T i) L (!high b i)

theorem forever (h : Boot x T L b) : Forever (row x T rotor) T L b := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    exact periodic (f:=rotor) (k:=0) (n:=1) (fun _ _=>rfl) x T i (by
      simpa [atRecord,line,width] using l)
  · intro i
    have v := (all h rotor) i
    rw [valueAt] at v
    exact ⟨v.1,active v.2⟩
  intro n
  have a := changed h rotor n
  refine ⟨a,?_⟩
  intro i l
  have v := a.2.2.2 i l
  rw [changedAt b l] at v
  exact active v

end Rule30.TrackSpool.Spindle.Axle.Dial.Stream
