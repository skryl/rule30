import Rule30.BobbinRelayRailFifteenBranchPickLow
import Rule30.BobbinRelayRailFifteenBranchPickHigh

/-!
One common stock window. The incoming control rewrites the first
six cells. Every possible count, including zero, is carried through
the selected panel into the standard unrotated train.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Tape} {n i : Nat} {b : Bool}

theorem base (h : At x n mark) (w : Window x n 377 (panel b)) :
    Has x (n+377) (3+b.toNat) := by
  cases b
  · exact provenFor lastFive_ok (s:=pathLow) (w:=bits false) h w checkedLow
  · exact provenFor lastFive_ok (s:=pathHigh) (w:=bits true) h w checkedHigh

theorem add (h : At x n (line i)) (w : Window x n 377 (panel b)) :
    Has x (n+377) (i+(3+b.toNat)) := by
  induction i generalizing x with
  | zero => rw [Nat.zero_add];exact base h w
  | succ i ih =>
    obtain ⟨p,t⟩ := At.take (a:=pulse) (b:=line i) h
    have e : At x (n+377) pulse15 := (w.sweep p).trans (cycle b).1
    rw [Nat.succ_add]
    exact e.extend (b:=train (i+(3+b.toNat))) (ih t (w.cycle p (cycle b).2))

theorem splice (w : Window x n 19 (plate b))
    (z : Window x (n+19) 358 tailWord.testBit) : Window x n 377 (panel b) := by
  intro j hj
  by_cases l : j<19
  · exact (w j l).trans ((literal b).1 ⟨j,l⟩).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [←Nat.add_assoc]
  exact (z k (by omega)).trans ((literal b).2 ⟨k,by omega⟩).symm

theorem made (h : At x n (incoming b i)) (w : Window x n 377 stock) :
    Window (passes x 1) n 377 (panel b) := by
  have p : Window x n 19 start := fun j hj => (w j (by omega)).trans (if_pos hj)
  obtain ⟨a,t⟩ := emit h p
  have z : Window x (n+19) 358 (fill cold tailWord.testBit) := by
    intro j hj
    rw [Nat.add_assoc,w _ (by omega),stock,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  apply splice a
  have v := z.send
  rwa [t,unpack] at v

theorem panelTest (h : At x n (incoming b i)) (w : Window x n 377 stock) :
    (∀ j<6,passes x 1 (n+j)=(if j=5 then !b else b)) ∧ (∀ j,6≤j → j<377 → passes x 1 (n+j)=panel false j) := by
  have a (b : Bool) : (∀ j : Fin 6,panel b j.val=(if j.val=5 then !b else b)) ∧
      (∀ j : Fin 377,6≤j.val → panel b j.val=panel false j.val) := by
    cases b <;> decide +kernel
  have r := made h w
  exact ⟨fun j l => (r j (by omega)).trans ((a b).1 ⟨j,l⟩),
    fun j l m => (r j m).trans ((a b).2 ⟨j,m⟩ l)⟩

theorem pulseGain (h : At x n (incoming b i)) (w : Window x n 377 stock) :
    Has (passes x 1) (n+377) (i+(3+b.toNat)) :=
  add (first h).2 (made h w)

theorem selected (h : At x n (incoming b i)) (w : Window x n 377 stock) :
    Has (passes x 46) (n+377) (i+b.toNat) := by
  have p := (pulseGain h w).drop (j:=3) (by omega)
  rw [←passes_add,show i+(3+b.toNat)-3=i+b.toNat by omega] at p
  exact p

theorem debit (h : At x n (incoming b i)) (w : Window x n 377 stock) (ok : 0<i+b.toNat) :
    Has (passes x 61) (n+377) (i+b.toNat-1) := by
  have p := (pulseGain h w).drop (j:=4) (by omega)
  rw [←passes_add,show i+(3+b.toNat)-4=i+b.toNat-1 by omega] at p
  exact p

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
