import Rule30.ForwardLoomForgeHead

/-! Read all the packets already emitted, on a single physical row.
Empty commands occupy vacant slots. The concatenation of the occupied
pairs is the generated part of the actual tag tape. -/
namespace Rule30.ForwardLoom.Forge

def address (n k i : Nat) := port (↑k-(↑n+↑i))+offset n i
def pending (x : Row) (n k : Nat) : Nat → Word
  | 0 => []
  | m+1 => pending x n k m ++ decode x (address n k m)

variable (w : Word) (k : Nat)

theorem carried (i : Nat) (l : i<w.length) :
    let q := address w.length k i
    let z := run (board w) (period*k+9)
    z q=(slot i && w[i]) ∧ z (q+2)=w[i] ∧ z (q+6)=w[i] ∧
      decode z q=issue (slot i) w[i] := by
  have g := loadPins (s:=line w) (i:=i) (b:=w[i]) (k:=k)
    (p:=↑k-(↑w.length+↑i)) (n:=w.length)
    (by rw [show ↑k-(↑k-(↑w.length+↑i):Int)=↑w.length+↑i by omega,loaded w i l])
  dsimp only at g
  rw [←run_add] at g
  exact g.2.2.2

theorem stored (m : Nat) (e : m≤w.length) :
    pending (run (board w) (period*k+9)) w.length k m=jobs 0 (w.take m) := by
  induction m with
  | zero => simp [pending,jobs]
  | succ m ih =>
    have q : m<w.length := by omega
    rw [pending,ih (by omega),(carried w k m q).2.2.2,
      List.take_succ_eq_append_getElem q,jobs_append,List.length_take,
      Nat.min_eq_left (by omega),Nat.zero_add,jobs,jobs,List.append_nil]

theorem queue (e : k≤w.length) :
    (epoch w k).tape=w.drop k ++
      pending (run (board w) (period*k+9)) w.length k k := by
  rw [stored w k k e,during w k e]
  rfl

theorem receive (i : Nat) (l : i<w.length) :
    let q := offset w.length i
    let z := run (board w) (period*(w.length+i)+9)
    z q=(slot i && w[i]) ∧ z (q+6)=w[i] ∧ decode z q=emitted (epoch w i) := by
  have h := carried w (w.length+i) i l
  dsimp only at h
  rw [show address w.length (w.length+i) i=offset w.length i by unfold address port;omega] at h
  rw [present _ _ _ (List.getElem?_eq_getElem l)]
  exact ⟨h.1,h.2.2⟩

end Rule30.ForwardLoom.Forge
