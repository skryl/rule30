import Rule30.DoubleRelayWatchColumnTransfer

/-!
A true DECJZ X to INC Y loop on the same two registers.
Pairs of Y instructions drain Y to its low bit. The two zero
exits use different DECJZ X instructions. One of them increments Y
again before the next pass. The next value of Y is the raw bit
written during the preceding positive X record.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire

inductive Label where
  | first | second | test | bypass | bump | spin | halt
  deriving Repr, DecidableEq

def table : Label → Instr Label
  | .first => .decY .second .test
  | .second => .decY .first .bypass
  | .test => .decX .bump .halt
  | .bypass => .decX .first .spin
  | .bump => .incY .first
  | .spin => .decY .spin .spin
  | .halt => .halt

def begin (a y : Nat) : Config Label := ⟨.first,a,y⟩
def low (y : Nat) := decide (y%2=1)
def live (a : Nat) (q : Bool) : Nat → Config Label
  | 0 => ⟨if q then .test else .second,a,0⟩
  | n+1 => if n%2=0 then ⟨.first,a,n+q.toNat⟩ else ⟨.second,a,n+(!q).toNat⟩
def written (a : Nat) (q : Bool) : Config Label :=
  if q then
    if a=0 then ⟨.halt,0,0⟩ else ⟨.bump,a-1,0⟩
  else ⟨.bypass,a,0⟩
def rest : Config Label := ⟨.spin,0,0⟩

variable (a y n : Nat) (q : Bool)

theorem start : live a (low y) (count y)=begin a y := by
  rw [count,live,if_pos (by omega)]
  rcases (show y%2=0 ∨ y%2=1 by omega) with e|e <;> simp [begin,low,e] <;> omega

theorem active : ¬stopped table (live a q n) := by
  cases n <;> simp only [stopped,live] <;> split <;> simp [table]

theorem drain : step table (live a q (n+1))=live a (!q) n := by
  cases n with
  | zero => cases q <;> rfl
  | succ n =>
    have e (r : Bool) : n+1+r.toNat≠0 := by omega
    by_cases d : n%2=0
    · simp [live,d,show (n+1)%2≠0 by omega,step,table,e];omega
    simp [live,d,show (n+1)%2=0 by omega,step,table,e];omega

theorem enter : step table (live a q 0)=written a q := by
  cases q <;> cases a <;> rfl

theorem proceed : step table (written (a+1) q)=live a q 1 := by cases q <;> rfl
theorem retire : step table (written 0 false)=rest := rfl
theorem idle : step table rest=rest := rfl

theorem accept : stopped table (written a q) ↔ a=0 ∧ q=true := by
  cases q <;> cases a <;> simp [written,stopped,table]

theorem register : live a q 1=begin a q.toNat := by cases q <;> rfl

theorem flipAdd (m : Nat) :
    Layout.flip q (n+m)=Layout.flip (Layout.flip q n) m := by
  induction n generalizing q with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,Clock.alternate,Clock.alternate,ih]

theorem flipNot : Layout.flip (!q) n=(!Layout.flip q n) := by
  unfold Layout.flip
  split <;> rfl

theorem result : Layout.flip (low y) (count y+a)=decide ((a+y)%2=0) := by
  unfold low count Layout.flip
  apply Bool.eq_iff_iff.mpr
  split <;> simp <;> omega

end Rule30.Two.Feedback.Five.Watch.Wire
