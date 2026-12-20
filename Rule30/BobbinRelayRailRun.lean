import Rule30.BobbinRelayRailStock

/-!
On one tape each three scans generate a fresh register. Two separate
diagnostic experiments alter one bit of the old register or one bit of
the next instruction. Both leave the entire future instruction stock
intact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail
open RingScan Shadow.Control
set_option Elab.async false

def Holds (x : Tape) (n : Nat) (a : State) : Prop :=
  ∃ b, ∀ i<36,x (n+i)=register b a i

def Ahead (x : Tape) (n : Nat) (s : Tape) : Prop := drop x (n+36)=s

variable {x s : Tape} {n : Nat} {a : State} {b : Bool}

theorem Holds.view (h : Holds x n a) : Rail.view x n=bits a := by
  obtain ⟨b,h⟩ := h
  rw [Rail.view,h _ (by decide),h _ (by decide),h _ (by decide)]
  exact observeRegister _ _

theorem Holds.carries (h : Holds x n a) :
    inlet x (n+36)=key a := by
  obtain ⟨b,h⟩ := h
  rw [stream,agree (x:=drop x n) (y:=register b a) (i:=36) h]
  exact (stored a b _).1

theorem Holds.switched (h : Holds x n a) :
    inlet (flip x (n+16)) (n+36)=key (redirect a) := by
  obtain ⟨b,h⟩ := h
  have eq (i : Nat) (l : i<36) :
      drop (flip x (n+16)) n i=flip (register b a) 16 i := by
    rw [drop,flip,flip,replace,replace,h _ l,h 16 (by decide)]
    simp
  rw [stream,agree eq]
  exact (stored a b _).2

theorem Ahead.switched (h : Ahead x n s) : Ahead (flip x (n+16)) n s := by
  have e : drop (flip x (n+16)) (n+36)=drop x (n+36) := by
    funext i
    exact if_neg (by omega : n+36+i≠n+16)
  exact e.trans h

theorem Ahead.literal (h : Ahead x n (packed b s)) : x (n+36+2)=b := by
  have e := congrFun h 2
  exact e.trans (Rail.literal b)

theorem Ahead.change (h : Ahead x n (packed b s)) (c : Bool) :
    Ahead (replace x (n+36+2) c) n (packed c s) := by
  funext i
  rw [drop,replace,show x (n+36+i)=_ from congrFun h i]
  by_cases l : i<36
  · rw [packed,packed,Rec.concat,Rec.concat,if_pos l,if_pos l]
    by_cases p : i=2
    · subst i;rw [if_pos rfl,Rail.literal]
    rw [if_neg (by omega),outside _ _ _ l p]
  rw [if_neg (by omega),packed,packed,Rec.concat,Rec.concat,if_neg l,if_neg l]

theorem Holds.preserved (h : Holds x n a) (c : Bool) :
    Holds (replace x (n+36+2) c) n a := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,fun i l => ?_⟩
  rw [replace,if_neg (by omega),h _ l]

theorem transfer (h : inlet x (n+36)=key a) (k : Ahead x n (packed b s)) :
    Holds (passes x 3) (n+36) (act b a) ∧ Ahead (passes x 3) (n+36) s := by
  have eq (i : Nat) (l : i<36) : drop x (n+36) i=mask b i :=
    (congrFun k i).trans (if_pos l)
  constructor
  · refine ⟨b,fun i l => ?_⟩
    have e := congrFun (read x (n+36)) i
    rw [h,compare eq _ l,output _ _ _ l] at e
    exact e
  · apply unload (q:=boundary)
    · rw [stream,agree eq,h,terminal]
    rw [Rec.split,show drop x (n+36)=packed b s from k,packed,Rec.tail]

def seed (a : State) (f : Program) := Rec.concat (register false a) 36 (stock f 0)
def update (f : Program) (j : Nat) (a : State) : Nat → State
  | 0 => a
  | k+1 => act (f (j+k)) (update f j a k)

def value (a : State) (f : Program) (j : Nat) := update f 0 a j
def Live (x : Tape) (j : Nat) (a : State) (f : Program) :=
  Holds x (36*j) a ∧ Ahead x (36*j) (stock f j)

variable {j : Nat} {f : Program}

theorem start (a : State) (f : Program) : Live (seed a f) 0 a f := by
  refine ⟨⟨false,fun i l => ?_⟩,Rec.tail _ _ _⟩
  rw [Nat.mul_zero,Nat.zero_add]
  exact if_pos l

theorem Live.next (h : Live x j a f) :
    Live (passes x 3) (j+1) (act (f j) a) f := by
  obtain ⟨t,k⟩ := h
  rw [expose f j] at k
  rw [Live,show 36*(j+1)=36*j+36 by omega]
  exact transfer t.carries k

theorem Live.switched (h : Live x j a f) :
    Live (passes (flip x (36*j+16)) 3) (j+1) (act (f j) (redirect a)) f := by
  obtain ⟨t,k⟩ := h
  rw [expose f j] at k
  rw [Live,show 36*(j+1)=36*j+36 by omega]
  exact transfer t.switched k.switched

theorem Live.control (h : Live x j a f) (b : Bool) :
    Live (passes (replace x (36*j+36+2) b) 3) (j+1) (act b a) f := by
  obtain ⟨t,k⟩ := h
  rw [expose f j] at k
  rw [Live,show 36*(j+1)=36*j+36 by omega]
  exact transfer (t.preserved b).carries (k.change b)

theorem Live.instruction (h : Live x j a f) : x (36*j+36+2)=f j := by
  obtain ⟨_,k⟩ := h
  rw [expose f j] at k
  exact k.literal

theorem Live.many (h : Live x j a f) (k : Nat) :
    Live (passes x (3*k)) (j+k) (update f j a k) f := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show 3*(k+1)=3*k+3 by omega,passes_add]
    exact ih.next

theorem running (a : State) (f : Program) (j : Nat) :
    Live (passes (seed a f) (3*j)) j (value a f j) f := by
  simpa only [Nat.zero_add] using (start a f).many j

theorem common {f g : Program} {k : Nat} (eq : ∀ i≥k,f i=g i)
    (a c : State) (i : Nat) (hi : 36+42*k≤i) : seed a f i=seed c g i := by
  rw [seed,seed,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),
    finitePatch eq _ (by omega)]

theorem exterior {f : Program} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    ∃ b p, 0<p ∧ ∀ a, Repeats (seed a f) b p := by
  obtain ⟨b,p,hp,r⟩ := ultimate pos cycle
  refine ⟨36+b,p,hp,fun a i l => ?_⟩
  rw [seed,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),
    show i+p-36=i-36+p by omega,r _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail
