import Rule30.BobbinLogicTailResonanceQuotientOrigin

/-! Count independently set binary cells in front of the eight-unit
pilot. The first pass rewrites all stored 2s to 3s, making them
active cursor changes in front of the regenerated controller. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice.Pins
open Action (rep)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 16000

def slots (w : Word) := w.flatMap fun b => [false,b,false,false,false]
def load (w : Word) := slots w++input 8

theorem placed (w : Word) :
    scan 0 (load w) = ⟨0,rep [1] (w.count true)++(controller++rep cell 8)⟩ := by
  induction w with
  | nil => exact Energy.install _ _
  | cons b w ih =>
    change scan 0 (([false,b,false,false,false]++slots w)++input 8)=_
    rw [List.append_assoc,scan.append,List.count_cons]
    cases b
    · change pre [] (scan 0 (load w))=_
      rw [ih];rfl
    · change pre [1] (scan 0 (load w))=_
      rw [ih,rep];rfl

theorem stored (w : Word) :
    turns (scan 0 (load w)) 1=⟨4,rep [2] (w.count true)++(head++large)⟩ := by
  have a : Sends [0] [1] [0] [2] := ⟨rfl,rfl⟩
  have k := Fifo.Scale.copies a (w.count true)
  have e : send 0 (rep [1] (w.count true))=⟨0,rep [2] (w.count true)⟩ := by
    have a : (send 0 (rep [1] (w.count true))).write=0 := (List.cons.inj k.1).1
    have b : (send 0 (rep [1] (w.count true))).ones=rep [2] (w.count true) := k.2
    exact (show ∀s : State,s.write=0 → s.ones=rep [2] (w.count true) →
        s=⟨0,rep [2] (w.count true)⟩ from by
      rintro ⟨x,y⟩;simp;exact And.intro) _ a b
  rw [placed]
  change send 0 (_++_)=_
  rw [send.append,e]
  exact congrArg (pre _) initial

theorem armed (w : Word) :
    read (load w) (stamp (load w) 7) =
      ⟨4,rep [3] (w.count true)++(head++small)⟩ := by
  have a : Sends long [2] long [3] := by apply Reel.sound; decide +kernel
  have k := Sends.join (Fifo.Scale.copies a (w.count true)) firstPass
  have g := Fifo.Scale.closes (p:=4) (q:=4) (i:=long)
    (a:=rep [2] (w.count true)++(head++large)) (by rw [k.1];rfl)
  rw [k.2] at g
  rw [Fifo.exact,show 7=1+6 by rfl,turns.add,stored]
  exact g

def ready (n : Nat) := State.mk (4+phase n) (head++small)

theorem fire (w : Word) :
    read (load w) (stamp (load w) 8)=turn (ready (w.count true)) := by
  have d (n : Nat) : rep [3] n=Drift.shifts n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [rep,ih,Drift.shifts,Drift.shifts,List.replicate_succ];rfl
  have h := armed w
  rw [Fifo.exact] at h ⊢
  rw [show 8=7+1 by rfl,turns,h]
  change send 4 (_++_)=_
  rw [send.append,d,Drift.moved]
  exact (show ∀s : State,pre [] s=s by rintro ⟨x,y⟩;rfl) _

theorem safe {w : Tape} (h : (3 : Digit)∉w) :
    (send 4 w).write=4 ∧ (3 : Digit)∉(send 4 w).ones ∧
    ((send 4 w).ones=[] → w=[]) := by
  induction w with
  | nil => simp [send.nil]
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at h
    have k := (show ∀a : Digit, a≠3 → Fifo.next 4 a=4 ∧
      (3 : Digit)∉put 4 a ∧ put 4 a≠[] by decide) a (Ne.symm h.1)
    have z := ih h.2
    rw [send.cons,k.1,pre]
    exact ⟨z.1,by simp [k.2.1,z.2.1],fun e => (k.2.2 (List.append_eq_nil_iff.mp e).1).elim⟩

theorem lives {w : Tape} (h : (3 : Digit)∉w) (g : w≠[]) : ¬drains ⟨4,w⟩ := by
  rintro ⟨n,e⟩
  induction n generalizing w with
  | zero => exact g e
  | succ n ih =>
    rw [Nat.add_comm n 1,turns.add] at e
    have z := safe h
    have k : turns ⟨4,w⟩ 1=⟨4,(send 4 w).ones⟩ := congrArg (fun p => State.mk p _) z.1
    rw [k] at e
    exact ih z.2.1 (fun f => g (z.2.2 f)) e

def accepts (r : Digit) := r=1 ∨ r=3 ∨ r=4

theorem classify (r : Digit) :
    drains ⟨4+r,head++small⟩ ↔ accepts r := by
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide +revert
  rcases h with rfl|rfl|rfl|rfl|rfl
  · rw [Depth.drop _ 7,show turns ⟨4+0,head++small⟩ 7=⟨4,[4]⟩ by decide +kernel]
    exact iff_of_false (lives (by decide) (by decide)) (by unfold accepts;decide)
  · exact iff_of_true ⟨9,by decide +kernel⟩ (Or.inl rfl)
  · rw [Depth.drop _ 2,show turns ⟨4+2,head++small⟩ 2=⟨4,[4,0,1]⟩ by decide +kernel]
    exact iff_of_false (lives (by decide) (by decide)) (by unfold accepts;decide)
  · exact iff_of_true ⟨6,by decide +kernel⟩ (Or.inr (Or.inl rfl))
  · exact iff_of_true ⟨6,by decide +kernel⟩ (Or.inr (Or.inr rfl))

theorem result (w : Word) :
    (∃t,line source (load w) t=[]) ↔ accepts (phase (w.count true)) := by
  have a := fire w
  rw [Fifo.exact] at a
  rw [Fifo.halt,Depth.drop _ 8,a,←classify]
  exact (Depth.drop (ready (w.count true)) 1).symm

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice.Pins
