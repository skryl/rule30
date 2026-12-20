import Rule30.BobbinRelayRailTwinSample

/-!
Where can a second marker survive? If a record of width l returns
exactly after p scans starting at depth m, the preceding m output
trits agree with their p-shift whenever 2*m ≤ l. The input may be
arbitrary. This is a local restriction on the record, independent
of the rule used to synthesize it.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Boundary

variable {x y w : Tape} {n l m p : Nat}

theorem cone (h : Window x n l w) (k i : Nat) (lo : 2*k≤i) (hi : i<l) :
    steps x k (n+i)=steps w k i := by
  induction k generalizing i with
  | zero => exact h i hi
  | succ k ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    rw [Nat.add_comm 2 j] at hi lo
    rw [Nat.add_comm 2 j,←Nat.add_assoc,steps,steps,push,push,
      Nat.add_assoc,Nat.add_assoc,ih _ (by omega) hi,
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem at_edge (h : Window x n l w) (k : Nat) (lo : 2*(k+1)≤l) :
    state (steps x (k+1)) (n+l)=state (steps w (k+1)) l := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤l by omega)
  rw [Nat.add_comm 2 j] at *
  rw [←Nat.add_assoc,steps,steps,Growth.decode,Growth.decode,Nat.add_assoc,
    cone h k _ (by omega) (by omega),cone h k _ (by omega) (by omega)]

theorem output (h : Window x n l w) (lo : 2*m≤l) :
    trace (steps x m) (n+l) m=trace (steps w m) l m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [trace,trace,at_edge h k lo,steps,steps,RingScan.recover,RingScan.recover,ih (by omega)]

theorem agrees (a : Window (passes x m) n l w)
    (b : Window (passes y m) n l w) (lo : 2*m≤l) :
    trace x (n+l) m=trace y (n+l) m := by
  have t := (output a lo).trans (output b lo).symm
  rwa [cancel,cancel] at t

theorem repeated (a : Window (passes x m) n l w)
    (b : Window (passes x (m+p)) n l w) (lo : 2*m≤l) :
    trace x (n+l) m=trace (passes x p) (n+l) m := by
  rw [Nat.add_comm m p,passes_add] at b
  exact agrees a b lo

theorem cannot_mark (a : Window (passes x m) n l w)
    (b : Window (passes x (m+p)) n l w) (positive : 0<m)
    (different : state x (n+l)≠state (passes x p) (n+l)) :
    l<2*m := by
  apply Nat.lt_of_not_ge
  intro c
  have h := repeated a b (by omega)
  cases m with
  | zero => omega
  | succ k => exact different (List.cons.inj h).1

theorem no_cold_prefix (a : Window (passes x m) n l w)
    (b : Window (passes x (m+15)) n l w) (positive : 0<m)
    (h : At x (n+l) (cold::pulse)) : l<2*m := by
  have left : state x (n+l)=cold := (List.cons.inj h).1
  have right : state (passes x 15) (n+l)=hot := by
    have e : At x (n+l) ((cold::pulse.take 14)++[hot]) := h
    exact (List.cons.inj (At.take e).2).1
  exact cannot_mark a b positive (by rw [left,right];decide)

end Boundary

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
