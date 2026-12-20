import Rule30.BobbinRelayRailProfileHold

/-!
Every intervening visible register is independent of the stored bit.
A fixed twelve-scan release after any chosen number of complete cycles
recovers that bit and combines it with a fresh instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
open RingScan Carry Shadow.Control
set_option Elab.async false

def apparent : Nat → State
  | 0 => 1
  | i+1 => act false (apparent i)

theorem visibleStep {x s : Tape} {n : Nat} {a : State}
    (h : Contact.Ready x n a (packed false s)) :
    (∀ i<36,passes x 3 (n+i)=register false (act false a) i) ∧
    Contact.Ready (passes x 3) (n+36) (act false a) s := by
  have eq (i : Nat) (l : i<36) : drop x n i=mask false i :=
    (congrFun h.tail i).trans (if_pos l)
  have raw (i : Nat) (l : i<36) : drop (passes x 3) n i=register false (act false a) i := by
    rw [read,h.active,compare eq _ l,output _ _ _ l]
  refine ⟨raw,?_,?_⟩
  · rw [stream,agree raw]
    exact (stored _ _ _).1
  · apply unload (q:=boundary)
    · rw [stream,agree eq,h.active,terminal]
    rw [Rec.split,h.tail,packed,Rec.tail]

theorem seen (y v : Bool) (k : Nat) (s : Tape) :
    Contact.Ready (passes (start y v (blank k s)) (3*k))
      (72+36*k) (apparent k) s := by
  induction k generalizing s with
  | zero => exact (init y v s).active (heads y v).1
  | succ k ih =>
    rw [blankAdd,show 3*(k+1)=3*k+3 by omega,passes_add,
      show 72+36*(k+1)=72+36*k+36 by omega]
    exact (visibleStep (ih (packed false s))).2

theorem visible (y v : Bool) (s : Tape) {i k : Nat} (l : i<k) (r : Nat) (hr : r<36) :
    passes (start y v (blank k s)) (3*(i+1)) (72+36*i+r)=
      register false (apparent (i+1)) r := by
  rw [show k=i+(1+(k-i-1)) by omega,blankAdd,blankAdd,
    show 3*(i+1)=3*i+3 by omega,passes_add]
  exact (visibleStep (seen y v i (packed false (blank (k-i-1) s)))).1 r hr

def waiting : Trace := [hot,warm,hot,cold,hot,cold,hot,hot,warm,hot,cold,hot]

def hidden (v : Bool) : State := if v then 1 else 4

def supply (f : Program) := fillTrace waiting (stock f 0)
def prepare (n : Nat) (f : Program) := blank (count n) (supply f)
def recoverAt (y v : Bool) (n : Nat) (f : Program) := passes (held y v n (supply f)) 12

theorem size (x : Tape) (n k : Nat) : (trace x n k).length=k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [trace,List.length_cons,ih]

theorem latent (v : Bool) :
    odd v=waiting ++ (trits (key (hidden v)) ++ [hot]) := by
  decide +revert +kernel

theorem expose (y v : Bool) (n : Nat) (f : Program) :
    Contact.Ready (recoverAt y v n f) (cut n) (hidden v) (stock f 0) := by
  obtain ⟨h,e⟩ := hold y v n (supply f)
  rw [show 16=12+4 by decide,join,latent] at h
  obtain ⟨a,b⟩ := List.append_inj h (size _ _ 12)
  exact ⟨(front (k:=1) b).1,restore waiting a e⟩

theorem literal (y v : Bool) (n : Nat) (f : Program) :
    recoverAt y v n f (cut n+2)=f 0 := by
  have h := expose y v n f
  rw [Rail.expose f 0] at h
  exact (congrFun h.tail 2).trans (Rail.literal _)

theorem answer (y v : Bool) (n : Nat) (f : Program) (r : Nat) (l : r<36) :
    passes (recoverAt y v n f) 3 (cut n+r)=register (f 0) (act (f 0) (hidden v)) r := by
  have h := expose y v n f
  rw [Rail.expose f 0] at h
  have e (r : Nat) (hr : r<36) : drop (recoverAt y v n f) (cut n) r=mask (f 0) r :=
    (congrFun h.tail r).trans (if_pos hr)
  have a := congrFun (read (recoverAt y v n f) (cut n)) r
  rw [h.active,compare e _ l,output _ _ _ l] at a
  exact a

theorem result (y v : Bool) (n : Nat) (f : Program) :
    passes (recoverAt y v n f) 3 (cut n+3)=(v ^^ f 0) := by
  have t (v z : Bool) : register z (act z (hidden v)) 3=(v ^^ z) := by
    decide +revert +kernel
  rw [answer _ _ _ _ _ (by decide),t]

theorem continues (y v : Bool) (n : Nat) (f : Program) :
    Contact.Ready (passes (recoverAt y v n f) 3)
      (cut n+36) (act (f 0) (hidden v)) (stock f 1) := by
  have h := expose y v n f
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 36≤cut n by unfold cut;omega)
  rw [Nat.add_comm] at e
  rw [e] at h ⊢
  exact (Contact.advance h).2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
