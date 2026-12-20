import Rule30.BobbinRelayRailTwinStageRaceOpposedDrainRun

/-!
During the inverse-scheduled loop a new pair of adjacent cells
is sampled each round. The same spacetime offsets relative to the
round apply to all inputs. The pair changes to 10 exactly at zero.
One tick earlier the first ray still held a constant high.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x : Tape} {n i j r d k : Nat} {a : Bool}

theorem alarm (h : Loaded x (n+1) i j a) (u : drop x (n+1)=base) :
    passes x 2 n=true ∧ scan x n=(j==0) ∧ scan x (n+1)=(j != 0) := by
  have e : trace x (n+1) 2=[if j=0 then hot else cold,hot] := by
    cases j with
    | zero => exact (At.take (a:=[hot,hot]) (b:=endMark.drop 2) h.rear).1
    | succ j =>
      have v := (At.take (a:=pulse) (b:=train pulse endMark j) h.rear).1
      exact (At.take (a:=[cold,hot]) (b:=pulse.drop 2) v).1
  have p : state (scan x) (n+1)=hot := (List.cons.inj (List.cons.inj e).2).1
  have q : state x (n+1)=(if j=0 then hot else cold) := (List.cons.inj e).1
  have z : x (n+1)=true := congrFun u 0
  change (state (scan x) (n+1)).bit=true ∧ (state x (n+1)).bit=_ ∧
    ((state x (n+1)).next (x (n+1))).bit=_
  rw [p,q,z]
  cases j <;> simp <;> decide +kernel

def stamp (d r : Nat) := date (d+268*r) (45*r+1)
def clock (d r : Nat) := stamp d r+1

theorem ordered (e : 2≤d) (r : Nat) : stamp d r+1<stamp d (r+1) := by
  have a := Nat.lt_two_pow_self (n:=d+268*r)
  have b := Nat.lt_two_pow_self (n:=d+268*(r+1))
  have g : 2^(d+268*r)*2≤2^(d+268*(r+1)) := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold stamp date
  omega

theorem pulseBit (hn : 2≤n+1) (h : Loaded x (n+1) i j a)
    (u : drop x (n+1)=base) (l : r≤j) (e : n+2≤d) :
    atTime x (stamp d r-1) (n+268*r)=true ∧
    atTime x (stamp d r) (n+268*r)=(r==j) ∧
    atTime x (stamp d r) (n+268*r+1)=(r != j) := by
  obtain ⟨v,w⟩ := run hn h u l
  rw [show n+1+268*r=n+268*r+1 by omega] at v w
  have f := alarm v w
  have z : (j-r==0)=(r==j) := by
    by_cases v : r=j
    · subst r;simp
    rw [beq_eq_false_iff_ne.mpr v,beq_eq_false_iff_ne.mpr (show j-r≠0 by omega)]
  rw [z,show (j-r != 0)=(r != j) by simp only [bne,z]] at f
  rw [stamp,show date (d+268*r) (45*r+1)-1=date (d+268*r) (45*r+2) by unfold date;omega,
    observe _ _ _ _ (by omega) (by omega),observe _ _ _ _ (by omega) (by omega),
    observe _ _ _ _ (by omega) (by omega),passes_add,passes_add]
  exact f

theorem forward (hn : 2≤n+1) (h : Loaded x (n+1) i j a)
    (u : drop x (n+1)=base) (l : r≤j) (e : n+2≤d) (t : k≤i+15*r) :
    atTime x (clock d r+15*k) (n+268*r)=(k != i+15*r) := by
  have v := (run hn h u l).1
  rw [show n+1+268*r=n+268*r+1 by omega] at v
  have f := forward_sample v.ahead t
  rw [run_eq] at f
  have eq : clock d r=date (d+268*r) (45*r) := by
    have a := Nat.lt_two_pow_self (n:=d+268*r)
    unfold clock stamp date
    omega
  have same : ∀p<d+268*r,steps x (clock d r) p=passes x (45*r) p := by
    intro p hp
    rw [eq,←run_eq,observe _ _ _ _ (by omega) hp]
  rw [run_eq,steps_add,through same _ _ (by omega)]
  exact f

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
