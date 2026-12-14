import Rule30.CompassDock

/-!
The initial stock extends over the 930 rays reached by the earliest
of the two signals. The preceding cells provide a prescribed common
tape at their next simultaneous checkpoint.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Motion (Tape Left)
open Ruler
open Dispatch (makeColumn)

def cable (w : Tape) : Nat → Nat → Bool
  | 0 => fun t => stock (57+t) (-929)
  | 1 => fun t => stock (57+t) (-930)
  | n+2 => makeColumn 808 (w n) (cable w (n+1)) (cable w n)

def bus (w : Tape) (n : Nat) : Bool :=
  if n<8 then (240:Nat).testBit (7-n) else
  if n<938 then stock 57 (7-n) else cable w (n-938+2) 0

def Ready (c : Nat) (w : Tape) (x : Row) :=
  Record c x ∧ Left x (-1) w

def synchronized (x : Row) := shift (frame x 808) (-930)

variable {b : Bool} {y : Row} {w : Tape}

theorem tip.virtual (t : Nat) (a : Left y 7 (bus w)) (j : Int) (lo : -930≤j) :
    frame y t j=frame (dock y) t j := by
  apply Ruler.same (a:= -930) _ _ _ lo
  intro k hk
  rw [dock]
  split
  · have u := a (7-k).toNat
    rw [show (7:Int)-↑(7-k).toNat=k by omega,bus,if_neg (by omega),
        if_pos (by omega),show (7:Int)-↑(7-k).toNat=k by omega] at u
    exact u
  rfl

theorem tip.record (h : tip b y) (a : Left y 7 (bus w)) :
    Record b.toNat (synchronized y) := by
  have l := h.lane.1
  have m := gap_nonneg b.toNat
  have step (j : Int) (lo : 0≤j) :
      synchronized y j=frame (dock y) 808 (j-930) := by
    rw [synchronized,shift,show j+ -930=j-930 by omega,tip.virtual _ a _ (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro j lo hi
    rw [step _ lo,l.early _ (by omega),stock,stock]
    apply bit.same
    omega
  · intro k hk
    rw [step _ (by omega),show gap b.toNat+k-930=gap b.toNat-930+k by omega]
    exact l.2.1.1 _ hk
  obtain ⟨a,lt,e⟩ := l.2.1.2
  refine ⟨a,lt,fun k hk => ?_⟩
  rw [step _ (by omega),show gap b.toNat+↑(form b.toNat).span+k-930=
    gap b.toNat-930+↑(form b.toNat).span+k by omega]
  exact e _ hk

theorem tip.side (h : tip b y) (a : Left y 7 (bus w))
    (t : Nat) (lt : t<808) (j : Nat) (lo : j<2) :
    frame y t (-929-j)=cable w j t := by
  have m := gap_nonneg b.toNat
  rw [tip.virtual _ a _ (by omega),h.lane.2 t lt _ (by omega)]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rw [cable] <;> rfl

theorem tip.propagate (h : tip b y) (a : Left y 7 (bus w))
    {t : Nat} (le : t≤808) (d : Nat) :
    frame y t (-931-d)=cable w (d+2) t := by
  induction t generalizing d with
  | zero =>
    rw [origin,show (-931:Int)-d=7-↑(938+d:Nat) by omega,
        a,bus,if_neg (by omega),if_neg (by omega),show 938+d-938=d by omega]
  | succ t ih =>
    have prev (j : Nat) : frame y t (-929-j)=cable w j t := by
      by_cases lt : j<2
      · exact h.side a _ (by omega) j lt
      have v := ih (by omega) (j-2)
      rw [show (-931:Int)-↑(j-2:Nat)= -929-j by omega,Nat.sub_add_cancel (by omega)] at v
      exact v
    rw [add,tick,ih (by omega),show (-931:Int)-d+1= -929-↑(d+1:Nat) by omega,
      show (-931:Int)-d+2= -929-d by omega,prev,prev]
    conv => rhs;rw [cable,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [cable]

theorem tip.sync (h : tip b y) (a : Left y 7 (bus w)) :
    Ready b.toNat w (synchronized y) := by
  refine ⟨h.record a,fun d => ?_⟩
  rw [synchronized,shift,show (-1:Int)-d+ -930= -931-d by omega,
      h.propagate a (by decide),cable,Dispatch.makeColumn.end_at]

end Rule30.Rotor.Front.Pair.Compass.Port
