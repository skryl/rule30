import Rule30.DoubleRelayBobbinTrackPulseGapCarrier
import Rule30.Packet

/-! Two optional one-site diagnostics in one autonomous trajectory. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Carrier
open Plan
set_option Elab.async false

def setAt (b c : Bool) (t : Nat) (x : Row) : Row :=
  if t=20 then write x b else if t=57 then write x c else x

def branch (x : Row) (b c : Bool) : Nat → Row
  | 0 => x
  | i+1 => setAt b c (i+1) (step (branch x b c i))

theorem unmodified (x : Row) (b c : Bool) (t : Nat) (i : Int)
    (h : i≠3 ∨ (t+1≠20 ∧ t+1≠57)) :
    branch x b c (t+1) i=step (branch x b c t) i := by
  rw [branch,setAt]
  split
  · rw [write,if_neg (by omega)]
  split
  · rw [write,if_neg (by omega)]
  rfl

theorem follows (x : Row) (b c : Bool) : plan.Follows (branch x b c) := by
  refine ⟨fun t i l => unmodified _ _ _ _ _ (Or.inl (by omega)),?_⟩
  intro t a i _
  apply unmodified
  right
  constructor
  · intro h
    exact a (Or.inr ⟨_,sent 0,h⟩)
  intro h
  exact a (Or.inr ⟨_,sent 1,h⟩)

theorem unchanged (x : Row) (b c : Bool)
    (u : step (branch x b c 19) 3=b) (v : step (branch x b c 56) 3=c) :
    branch x b c=run x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,←ih]
    funext i
    by_cases e : i≠3
    · exact unmodified _ _ _ _ _ (Or.inl e)
    have : i=3 := by omega
    subst i
    by_cases w : t=19
    · subst t
      exact u.symm
    by_cases z : t=56
    · subst t
      exact v.symm
    exact unmodified _ _ _ _ _ (Or.inr (by omega))

def initial (a : Bool) := if a then 117382 else 117398
def row (a : Bool) (east : Row) :=
  plan.board fun i => if i≤121 then (initial a).testBit (i-1).toNat else east i

theorem installed (a : Bool) (east : Row) : plan.Installed (row a east) := loaded _ _

theorem single (a b : Bool) (east : Row) (i : Int) (e : i≠5) :
    row a east i=row b east i := by
  unfold row board
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · exact (by decide +kernel : ∀u v : Bool,∀k : Fin 121,k.val≠4 →
      (initial u).testBit k.val=(initial v).testBit k.val)
      a b ⟨(i-1).toNat,by omega⟩ (show (i-1).toNat≠4 by omega)
  · rfl

theorem seed (a : Bool) (east : Row) : Packet.Has (row a east) 1 121 (initial a) := by
  intro i l
  by_cases e : i<2
  · have d : i=0 ∨ i=1 := by omega
    rcases d with rfl|rfl <;> cases a <;> rfl
  rw [row,Plan.east _ _ _ (by omega),if_pos (by omega),show (1+↑i-1:Int).toNat=i by omega]

def controls : Nat := 0x17f7fdfdffbfbff7f7fdfdffbfbfefe


def tiny (t : Nat) :=
  (List.range 3).any (fun i => (t == anchor i) ||
    (List.range (i+1)).any (fun j => t == probe i+19*j))

theorem short {t : Nat} (h : t<121) : plan.ask t=tiny t := by
  apply Bool.eq_iff_iff.mpr
  change request t=true ↔ _
  rw [asked]
  simp only [tiny,List.any_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,e⟩
    have q : i<3 := by
      by_cases z : i<3
      · exact z
      have l := monotone (i:=3) (j:=i) (by omega)
      have a := (limits e).1
      rw [show anchor 3=168 by rfl] at l
      omega
    refine ⟨i,q,?_⟩
    simpa [group,Nat.lt_succ_iff] using e
  rintro ⟨i,_,e⟩
  exact ⟨i,by simpa [group,Nat.lt_succ_iff] using e⟩

theorem control : ∀t : Fin 121,plan.clock t.val=controls.testBit t.val := by
  intro t
  rw [clock,retry,short t.isLt,short (t:=t.val-8) (by omega)]
  exact (by decide +kernel : ∀j : Fin 121,
    (!(tiny j.val || (true && decide (8≤j.val) && tiny (j.val-8))))=
      controls.testBit j.val) t

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Carrier
