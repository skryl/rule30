import Rule30.QuickStopCadenceParityTime

/-! At each contact the same four-column observation recovers the cyclic tag configuration. The phase also gives the wait for the next contact. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Parity

def source (a b : Bool) (k : Nat) := iterateSource CTS.next (start a b) k
def contact (a b : Bool) (k : Nat) := scan (board a b) (date k)

variable {a b : Bool} {c : Cfg} {k : Nat} {w : Window}

theorem advanceState (c : Cfg) (k : Nat) :
    iterateSource CTS.next c (k+1)=CTS.next (iterateSource CTS.next c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (CTS.next c)

theorem rotation (v : ¬CTS.halted c) : (CTS.next c).phase=rotate c.phase := by
  unfold CTS.next
  cases h : c.tape with
  | nil => exact False.elim (v h)
  | cons => rfl

theorem stage (u : before (start a b) k) :
    (source a b k).phase=(⟨k%3,by omega⟩:Phase) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (fun j r => u j (by omega))
    unfold source at h ⊢
    rw [advanceState,rotation (u k (by omega)),h]
    apply Fin.ext
    change (k%3+1)%3=(k+1)%3
    omega

theorem view (u : before (start a b) k) :
    visible (contact a b k) (source a b k)=true := by
  have q := ((load a b).visit u).read
  have m : contact a b k=scan (run (board a b) (11*k)) (offset (source a b k).phase) := by
    funext t i
    rw [stage u,contact,date,scan,scan,←run_add,Nat.add_assoc]
  rw [m]
  exact q

theorem shown (v : visible w c=true) :
    clock w=c.phase ∧ tape w=c.tape ∧ (c.tape=[] ∨ head w=c.tape.headD false) := by
  simp only [visible,Bool.and_eq_true,decide_eq_true_eq] at v
  exact ⟨v.1.1,v.1.2,v.2⟩

theorem readout (u : before (start a b) k) :
    decode (contact a b k)=source a b k := by
  obtain ⟨e,f,_⟩ := shown (view u)
  rw [decode,e,f]

theorem selected (u : before (start a b) (k+1)) :
    let w := contact a b k
    let c := source a b k
    head w=c.tape.headD false ∧
    append w=(if c.tape.headD false then table.rules c.phase else []) ∧
    date (k+1)=date k+spacing (clock w) := by
  dsimp only
  have h : before (start a b) k := fun i l => u _ (by omega)
  obtain ⟨e,_,v⟩ := shown (view h)
  have r := v.resolve_left (u k (by omega))
  refine ⟨r,by rw [append,r,e];rfl,?_⟩
  rw [e,stage h,date,date]
  have y : ∀ p : Phase,11+offset (rotate p)=offset p+spacing p := by decide +kernel
  have z := y ⟨k%3,by omega⟩
  rw [show (⟨(k+1)%3,by omega⟩:Phase)=rotate ⟨k%3,by omega⟩ by
    apply Fin.ext;change (k+1)%3=(k%3+1)%3;omega]
  omega

theorem successor (u : before (start a b) (k+1)) :
    let w := contact a b k
    tape (contact a b (k+1))=(tape w).tail ++ append w := by
  have h : before (start a b) k := fun i l => u _ (by omega)
  dsimp only
  rw [(shown (view u)).2.1,(shown (view h)).2.1,(selected u).2.1,
    source,advanceState,source,CTS.next]
  cases e : (iterateSource CTS.next (start a b) k).tape with
  | nil => exact False.elim (u k (by omega) e)
  | cons y ys => cases y <;> simp

end Rule30.Quick.Stop.Free.Port.Cadence.Parity
