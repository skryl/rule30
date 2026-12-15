import Rule30.DoubleTapePentRadixRegisterOrbit

/-!
Store all four possible pairs through any number of further
stationary returns. The zero detector stays quiet even for 00.
A separate instruction can then consume the retained pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
set_option Elab.async false

def hold : Keys := (6,5,8)
def kept (q : Bits) : State := [1,4,2,3][idx q]!

theorem held (q : Bits) :
    result hold q=kept q ∧ pins (kept q)=q ∧ kept q≠0 := by
  rcases q with ⟨a,b⟩;cases a <;> cases b <;> exact ⟨rfl,rfl,by decide⟩

theorem distinguish {q v : Bits} (h : kept q=kept v) : q=v := by
  rw [←(held q).2.1,h,(held v).2.1]

def once (j : Nat) (m : Bits) : Changes := fun i => if i=j then m else (false,false)

variable {p : Program} {i n : Nat} {s : State} {e : Changes} {m : Bits}

theorem no_change (p : Program) (s : State) (e : Changes) (i : Nat)
    (h : e i=(false,false)) : serial p s e i=stored p s e i := by
  rw [serial,h,toggle];simp

theorem raw (p : Program) (s : State) (i : Nat) :
    serial p s quiet i=stored p s quiet i := no_change _ _ _ _ rfl

theorem report (p : Program) (s : State) (e : Changes) (i : Nat) (q : State) :
    FiveRead.complete q (FiveRead.read (orbit p s e)) (6566*i+6069) ↔
      result (p i) (serial p s e i)=q := by
  rw [detected]
  constructor
  · rintro ⟨j,h,u⟩;rwa [show i=j by omega]
  exact fun h => ⟨i,rfl,h⟩

theorem next_value (p : Program) (s : State) (e : Changes) (i : Nat) :
    stored p s e (i+1)=pins (result (p i) (serial p s e i)) := rfl

theorem retain (p : Program) (s : State) (e : Changes) (i n : Nat)
    (h : ∀ k<n,p (i+k)=hold)
    (a : ∀ k<n,e (i+k+1)=(false,false)) :
    serial p s e (i+n)=serial p s e i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,no_change _ _ _ _ (a n (by omega)),next_value,
      h n (by omega),(held _).1,(held _).2.1]
    exact ih (fun k l => h k (by omega)) (fun k l => a k (by omega))

theorem waiting (p : Program) (s : State) (e : Changes) (i n : Nat)
    (h : ∀ k≤n,p (i+k)=hold)
    (a : ∀ k<n,e (i+k+1)=(false,false)) :
    let q := serial p s e i
    Pent.read (orbit p s e (6566*(i+n+1)))=kept q ∧
    orbit p s e (6566*(i+n+1)+545) (-253)=q.1 ∧
    orbit p s e (6566*(i+n+1)+545) (-250)=q.2 ∧
    ∀ r,FiveRead.complete r (FiveRead.read (orbit p s e)) (6566*(i+n)+6069) ↔ r=kept q := by
  have u := retain p s e i n (fun k l => h k (by omega)) a
  have w : result (p (i+n)) (serial p s e (i+n))=kept (serial p s e i) := by
    rw [h n (by omega),u,(held _).1]
  have g := sample p s e (i+n+1)
  rw [next_value,w,(held _).2.1] at g
  refine ⟨(control p s e (i+n)).trans w,g.1,g.2.1,fun r => ?_⟩
  rw [report,w,eq_comm]

theorem at_once (p : Program) (s : State) (i : Nat) (m : Bits) (j : Nat) (l : j≤i) :
    rows p s (once i m) j=rows p s quiet j ∧
    state p s (once i m) j=state p s quiet j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have e : once i m j=quiet j := if_neg (by omega)
    rw [rows,rows,state,state,u,v,e];exact ⟨rfl,rfl⟩

theorem injected (p : Program) (s : State) (i : Nat) (m : Bits) :
    serial p s (once i m) i=toggle (stored p s quiet i) m := by
  rw [serial,stored,(at_once p s i m i (by omega)).2,once,if_pos rfl];rfl

theorem survives (p : Program) (s : State) (i : Nat) (m : Bits) (n : Nat)
    (h : ∀ k<n,p (i+k)=hold) :
    serial p s (once i m) (i+n)=toggle (stored p s quiet i) m := by
  rw [retain _ _ _ _ _ h (fun k _ => if_neg (by omega)),injected]

theorem rewrite (p : Program) (s : State) (i : Nat) (m : Bits) (n : Nat)
    (h : ∀ k<n,p (i+k)=hold) :
    let q := toggle (stored p s quiet i) m
    orbit p s (once i m) (6566*(i+n)+555) (-256)=q.1 ∧
    orbit p s (once i m) (6566*(i+n)+559) (-256)=q.2 ∧
    Pent.read (orbit p s (once i m) (6566*(i+n+1)))=result (p (i+n)) q := by
  obtain ⟨_,_,u,_,v⟩ := sample p s (once i m) (i+n)
  rw [survives _ _ _ _ _ h] at u v
  exact ⟨u,v,by rw [control,survives _ _ _ _ _ h]⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
