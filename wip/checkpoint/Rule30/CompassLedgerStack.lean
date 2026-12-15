import Rule30.CompassLedgerReader

/-!
A packet has two copies of a unary gap with a unary width between
them. The receiver consumes this serial input once, left to right.
At every packet boundary the stack is a run of true above a run
of false. No comparison can disturb the lower run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ledger
open CTS (Program)

variable {p : Program}

def packet (g w : Nat) : List Letter :=
  List.replicate g .take ++ [.turn] ++ List.replicate w .bar ++
  [.release] ++ List.replicate g .put ++ [.close]

def feed (g w : Nat) (a : State p) := (packet g w).foldl tick a

def pile (d s : Nat) := List.replicate d true ++ List.replicate s false

def armed (j : Job p) (b : Bool) (r : Fin 7) (d s : Nat) :=
  state (.seek j b r) (pile d s)

def waiting (i : Slot p) (n : Nat) := state (p:=p) (.wait i) (List.replicate n false)

theorem push (a : State p) (w : Nat) :
    (List.replicate w Letter.bar).foldl tick a=
      {a with stack:=List.replicate (w*a.fee.units) false++a.stack} := by
  induction w generalizing a with
  | zero => simp
  | succ w ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    simp [tick,bar,Nat.succ_mul,←List.append_assoc]

theorem restore (a : State p) (j : Job p) (b : Bool) (r : Fin 7)
    (h : a.mode=.seek j b r) (g : Nat) :
    (List.replicate g Letter.put).foldl tick a=
      {a with stack:=List.replicate g true++a.stack} := by
  induction g generalizing a with
  | zero => simp
  | succ g ih =>
    rw [List.replicate_succ,List.foldl_cons,ih _ (by simp [tick,put,h])]
    simp [tick,put,h,List.replicate_succ',List.append_assoc]

theorem compare (j : Job p) (b : Bool) (r : Fin 7) (d s g : Nat) :
    (List.replicate g Letter.take).foldl tick (armed j b r d s)=
      ⟨.seek j b r,pile (d-g) s,decide (d<g),.zero⟩ := by
  induction g with
  | zero => simp [armed,state]
  | succ g ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    rcases Nat.lt_trichotomy d g with h|rfl|h
    · simp [tick,take,show d-g=0 by omega,show d-(g+1)=0 by omega,
        show d<g+1 by omega,pile]
      cases s <;> simp [List.replicate_succ]
    · cases s <;> simp [tick,take,pile,List.replicate_succ] <;> omega
    obtain ⟨n,e⟩ : ∃ n,d-g=n+1 := ⟨d-g-1,by omega⟩
    simp [tick,take,show ¬d<g+1 by omega,e,show d-(g+1)=n by omega,
      pile,List.replicate_succ] <;> omega

theorem keep (j : Job p) (b : Bool) (r : Fin 7) (d s g w : Nat) (h : g≤d) :
    feed g w (armed j b r d s)=armed j b (inc r) d s := by
  simp only [feed,packet,List.foldl_append,compare,decide_eq_false (by omega : ¬d<g),
    List.foldl_cons,List.foldl_nil,push]
  rw [restore _ j b (inc r) (by rfl)]
  simp [tick,turn,release,Fee.units,armed,state,pile,←List.append_assoc,
    Nat.add_sub_of_le h]

end Rule30.Rotor.Front.Pair.Compass.Ledger
