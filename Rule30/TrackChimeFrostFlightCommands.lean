import Rule30.TrackChimeFrostFlightRelease

/-! Each selected packet of a live command receives the first clean
reply on the next command's flight. The append selection is still
part of the auxiliary pulse filter. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line cursor)

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

def order (i : Nat) := 3*i+Snap.depth (line p w i).head?
def post (i : Nat) := addr p w (order p w i)
def send (i : Nat) := Snap.app p (cursor p i) (line p w i).head?
def visit (i k : Nat) := Snap.date p w i+k*Divider.span p w i
def pick (i k : Nat) := Snap.pack (send p w i)+k*8^(send p w i).length

omit layout in
theorem level (i : Nat) : Snap.rank p w i=origin p w+order p w i := by
  unfold Snap.rank origin Sieve.base order
  omega

omit layout in
theorem starts (i k : Nat) (h : line p w i=[] → k%2=0) :
    ∃b,visit p w i k=2^(origin p w+order p w i)*b ∧ b%2=1 := by
  rw [←level]
  exact Snap.factor p w i k h

theorem hit (i k : Nat) (h : line p w i=[] → k%2=0) :
    fails (row p w) (visit p w i k) (post p w i) := by
  obtain ⟨b,e,g⟩ := starts _ _ _ _ h
  exact (stop _ _ _ _ (launched _ _ _ _ _ e)).mpr
    ((fired _ _ _ _).mpr ⟨_,b,rfl,e,g⟩)

theorem sees (i k d : Nat) (h : line p w i=[] → k%2=0) (l : d≤8) :
    echo (row p w) (visit p w i k) (post p w i) d=decide (d<8) := by
  obtain ⟨b,e,g⟩ := starts _ _ _ _ h
  exact contact _ _ _ _ _ ((fired _ _ _ _).mpr ⟨_,b,rfl,e,g⟩) l

omit layout in
theorem transfer (i k : Nat) (h : line p w i≠[]) :
    visit p w i (pick p w i k)+2^(origin p w+order p w i)=visit p w (i+1) k := by
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil h
  have z := Snap.step p w i b v e
  have a : send p w i=Snap.app p (cursor p i) (some b) := by rw [send,e];rfl
  rw [visit,visit,pick,a,←level,Nat.add_mul,Nat.mul_assoc k,←Nat.add_assoc,
    Nat.add_right_comm _ (k*_ ),z.1,z.2]

theorem physicalReply (i k : Nat) (h : line p w i≠[]) :
    Reply (row p w) (Slate.start p w) (post p w i) (visit p w i (pick p w i k))
      (visit p w (i+1) k) := by
  obtain ⟨b,e,g⟩ := starts p w i (pick p w i k) (fun l => (h l).elim)
  rw [←transfer _ _ _ _ h]
  exact reply p w _ _ _ e g

theorem farther (i : Nat) : post p w i<post p w (i+1) := by
  have e (a : Option Bool) : Snap.depth a≤2 := by
    cases a with
    | none => decide
    | some a => cases a <;> decide
  have := e (line p w i).head?
  apply strict
  unfold order
  omega

theorem nextFlight (i : Nat) (h : line p w i≠[]) :
    Reply (row p w) (Slate.start p w) (post p w i) (visit p w i (Snap.pack (send p w i)))
      (Snap.date p w (i+1)) ∧
    fails (row p w) (Snap.date p w (i+1)) (post p w (i+1)) ∧ post p w i<post p w (i+1) := by
  have a := physicalReply p w i 0 h
  have b := hit p w (i+1) 0 (fun _ => rfl)
  simp only [visit,pick,Nat.zero_mul,Nat.add_zero] at a b ⊢
  exact ⟨a,b,farther p w i⟩

end Rule30.TrackChime.Frost.Flight
