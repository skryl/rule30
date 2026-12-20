import Rule30.BobbinRelayRailProfileTable

/-!
A complete 36-cell update of both the ordinary register and all sixteen
tracked scan depths. The three unknown deeper arrivals are allowed to
depend arbitrarily on the earlier history.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
open RingScan Carry Shadow.Control
set_option Elab.async false

structure Carries (x : Tape) (n : Nat) (t : Trace) (s : Tape) : Prop where
  known : trace x n 16=t
  tail : drop x n=s

variable {x s : Tape} {n : Nat} {u v : Trace}

theorem Carries.active (h : Carries x n u s) {a : State}
    (e : u=trits (key a) ++ u.drop 3) : Contact.Ready x n a s :=
  ⟨(front (k:=13) (h.known.trans e)).1,h.tail⟩

theorem transition (h : Carries x n u (packed false s)) {a : State}
    (head : u=trits (key a) ++ u.drop 3)
    (process : ∀ q,extend u (act false a) q=v) :
    (∀ i<36,passes x 3 (n+i)=register false (act false a) i) ∧
    Carries (passes x 3) (n+36) v s := by
  have eq (i : Nat) (l : i<36) : drop x n i=mask false i :=
    (congrFun h.tail i).trans (if_pos l)
  have input := (h.active head).active
  have raw (i : Nat) (l : i<36) :
      drop (passes x 3) n i=register false (act false a) i := by
    rw [read,input,compare eq _ l,output _ _ _ l]
  refine ⟨raw,?_,?_⟩
  · rw [step,cover raw,rear (k:=13) h.known]
    exact process _
  · apply unload (q:=boundary)
    · rw [stream,agree eq,input,terminal]
    rw [Rec.split,h.tail,packed,Rec.tail]

def blank (k : Nat) (s : Tape) : Tape :=
  match k with
  | 0 => s
  | i+1 => packed false (blank i s)

theorem blankAdd (k l : Nat) (s : Tape) : blank (k+l) s=blank k (blank l s) := by
  induction k with
  | zero => rw [Nat.zero_add,blank]
  | succ k ih => rw [Nat.succ_add,blank,blank,ih]

theorem between {b : Bool} (h : Carries x n (even b) (packed false s)) :
    (∀ i<36,passes x 3 (n+i)=register false 3 i) ∧
    Carries (passes x 3) (n+36) (odd b) s :=
  transition h (evenHead b) (fun q => (cycle b q).1)

theorem after {b : Bool} (h : Carries x n (odd b) (packed false s)) :
    (∀ i<36,passes x 3 (n+i)=register false 1 i) ∧
    Carries (passes x 3) (n+36) (even (!b)) s :=
  transition h (oddHead b) (fun q => (cycle b q).2)

theorem four {b : Bool} (h : Carries x n (even b) (blank 4 s)) :
    Carries (passes x 12) (n+144) (even b) s := by
  have t₁ := (between (s:=blank 3 s) h).2
  have t₂ := (after (s:=blank 2 s) t₁).2
  have t₃ := (between (s:=blank 1 s) t₂).2
  have t₄ := (after (s:=s) t₃).2
  rw [Bool.not_not] at t₄
  exact t₄

theorem repeatFour {b : Bool} (k : Nat) (h : Carries x n (even b) (blank (4*k) s)) :
    Carries (passes x (12*k)) (n+144*k) (even b) s := by
  induction k generalizing x n with
  | zero => exact h
  | succ k ih =>
    rw [show 4*(k+1)=4+4*k by omega,blankAdd] at h
    have e := ih (four h)
    rw [←passes_add,show 12+12*k=12*(k+1) by omega,
      show n+144+144*k=n+144*(k+1) by omega] at e
    exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
