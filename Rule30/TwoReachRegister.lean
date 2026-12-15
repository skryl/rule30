import Rule30.TwoReachRegisterLogic

/-!
An addressed control stream. Four independent questions are supplied
at each round. The carried register selects which question, and which
of the four transition rows, determines the next register. Questions
for unused addresses are evaluated but have no effect on that update.
-/
namespace Rule30.Two.Reach.Register

abbrev Deck := Nat → Card

def expand (c : Deck) : Program := fun j => (c (j/16)).slot (j%16)

def address (c : Deck) (s : Reg) : Nat → Reg
  | 0 => s
  | i+1 => (c i).step (address c s i)

theorem instruction (c : Deck) (i : Nat) {m : Nat} (h : m<16) :
    expand c (16*i+m)=(c i).slot m := by
  rw [expand,show (16*i+m)/16=i by omega,show (16*i+m)%16=m by omega]

theorem progress (c : Deck) (s : Reg) (i : Nat) {m : Nat} (h : m≤16) :
    let q := state (expand c) s (16*i)
    state (expand c) s (16*i+m)=if (c i).key<m then (c i).step q else q := by
  induction m with
  | zero => simp
  | succ m ih =>
    dsimp only
    rw [show 16*i+(m+1)=16*i+m+1 by omega,state,instruction c i h,Card.select _ _ h,ih (by omega)]
    by_cases e : (c i).key=m
    · rw [if_pos e,if_neg (by omega),if_pos (by omega)]
    rw [if_neg e]
    by_cases u : (c i).key<m
    · rw [if_pos u,if_pos (by omega)]
    rw [if_neg u,if_neg (by omega)]

theorem visits (c : Deck) (s : Reg) (i : Nat) :
    state (expand c) s (16*i)=address c s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,progress c s i (Nat.le_refl 16),if_pos (c i).key_lt,ih,address]

theorem duration (c : Deck) (i : Nat) {m : Nat} (h : m≤16) :
    turns (expand c) (16*i+m)=turns (expand c) (16*i)+m*(c i).cost := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 16*i+(m+1)=16*i+m+1 by omega,turns,instruction c i h,Card.slot_cost,ih (by omega),
      Nat.succ_mul m,Nat.add_assoc]

theorem clock (c : Deck) (i : Nat) :
    tick (expand c) (16*(i+1))=tick (expand c) (16*i)+208*(c i).cost ∧
    origin (expand c) (16*(i+1))=origin (expand c) (16*i)-96*(c i).cost := by
  unfold tick origin
  rw [Nat.mul_succ,duration c i (Nat.le_refl 16)]
  omega

def atPC (c : Deck) (s : Reg) (i : Nat) := cell (expand c) s (16*i)

theorem carried (c : Deck) (s : Reg) (i : Nat) :
    let u := address c s i
    atPC c s i 7=u.val.testBit 0 ∧ atPC c s i 4=u.val.testBit 1 ∧
    atPC c s i 5=decide (u≠0) := by
  have e := physical (expand c) s (16*i)
  rw [visits] at e
  exact e

def decode (x : Row) : Reg :=
  ⟨(x 7).toNat+2*(x 4).toNat,by cases x 7 <;> cases x 4 <;> decide⟩

theorem decoded {x : Row} {s : Reg} (l : x 7=s.val.testBit 0) (h : x 4=s.val.testBit 1) :
    decode x=s := by
  apply Fin.ext
  change (x 7).toNat+2*(x 4).toNat=s.val
  rw [l,h]
  clear l h x
  decide +revert +kernel

theorem current (c : Deck) (s : Reg) (i : Nat) : decode (atPC c s i)=address c s i :=
  decoded (carried c s i).1 (carried c s i).2.1

/-- Directly from one physical pair of sites to the next. -/
theorem selects (c : Deck) (s : Reg) (i : Nat) :
    let q := decode (atPC c s i)
    decode (atPC c s (i+1))=(c i).target q ((c i).tests q).bit := by
  rw [current,current,address];rfl

def tail (c : Deck) (i : Nat) : Deck := fun j => c (i+j)

theorem changed (c : Deck) (s : Reg) (i m : Nat) :
    decode (later (expand c) s (16*i) (16*(m+1)))=
    address (tail c i) (swap (decode (atPC c s i))) (m+1) := by
  have e := future (expand c) s (16*i) (16*m+15)
  rw [show 16*m+15+1=16*(m+1) by omega] at e
  have u := decoded e.1 e.2.1
  have a : (fun j => expand c (16*i+j))=expand (tail c i) := by
    funext j
    rw [expand,expand,tail,show (16*i+j)/16=i+j/16 by omega,
      show (16*i+j)%16=j%16 by omega]
  rw [u,resume,a,visits,visits,current]

theorem next_changed (c : Deck) (s : Reg) (i : Nat) :
    let q := swap (decode (atPC c s i))
    decode (later (expand c) s (16*i) 16)=(c i).target q ((c i).tests q).bit := by
  exact changed c s i 0

theorem fixed (c : Deck) (s : Reg) {i k : Nat} (positive : 0<k)
    (h : ∀ j, i≤j → c (j+k)=c j) :
    Rotor.Front.Pulse.eventuallyRepeats (input (expand c) s) := by
  apply periodic _ _ (16*i) (16*k) (by omega)
  intro j l
  rw [expand,expand,show (j+16*k)/16=j/16+k by omega,
    show (j+16*k)%16=j%16 by omega,h _ (by omega)]

end Rule30.Two.Reach.Register
