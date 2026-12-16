import Rule30.CouplerWindow
import Rule30.QueueVetoAlarm

/-! A stationary four-cell test, written 111??0 with the two
question marks unconstrained. It precedes the first station report
by exactly two ticks. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry QueueVeto.Contact
namespace Window

def Primed (x : Row) (b : Int) (p : Nat) :=
  Lower x b p ∧ 16≤bound x b p

def Triple (x : Row) (b : Int) :=
  x (b-2)=true ∧ x (b-1)=true ∧ x b=true

def marker (x : Row) (b : Int) (t : Nat) :=
  Triple (run x t) b ∧ run x t (b+3)=false

variable {x : Row} {b : Int} {p t : Nat}

theorem prime (l : Lower x b p) (q : Quiet x b t) (z : 16≤t) :
    Primed (run x t) b (p+t) := by
  have e := history l q
  exact ⟨wall l q,by omega⟩

theorem load (l : Lower x b 11) (w : Has x (b+1) 5 0x16) :
    Primed x b 11 ∧ Quiet x b 2 := by
  have a1 : x (b+1)=false := by
    rw [show b+1=b+1+↑(0:Nat) by omega,←w _ (by decide)]
    decide
  have a2 : x (b+2)=true := by
    rw [show b+2=b+1+↑(1:Nat) by omega,←w _ (by decide)]
    decide
  have a3 : x (b+3)=true := by
    rw [show b+3=b+1+↑(2:Nat) by omega,←w _ (by decide)]
    decide
  have a4 : x (b+4)=false := by
    rw [show b+4=b+1+↑(3:Nat) by omega,←w _ (by decide)]
    decide
  have a5 : x (b+5)=true := by
    rw [show b+5=b+1+↑(4:Nat) by omega,←w _ (by decide)]
    decide
  have d : ¬hit x b := fun r => Bool.false_ne_true (a1.symm.trans r.2)
  refine ⟨⟨l,?_⟩,?_⟩
  · rw [bound,a1,a2,a3,a4,a5]
    decide
  intro j h
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · exact d
  intro f
  exact Bool.false_ne_true (f.1.symm.trans ((l.next d).current.trans (by decide)))

theorem Primed.wait (h : Primed x b p) (q : Quiet x b t) :
    Primed (run x t) b (p+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have i := ih (fun j r => q j (by omega))
    have g := progress i.1 (q t (by omega))
    have v := i.2
    rw [run,←Nat.add_assoc]
    exact ⟨i.1.next (q t (by omega)),by omega⟩

theorem triple_iff (l : Lower x b p) : Triple x b ↔ p%13=9 := by
  have table : ∀ i : Fin 13,
      (ground i.val 2=true ∧ ground i.val 1=true ∧ clock i.val=true) ↔ i.val=9 :=
    by decide +kernel
  have e := table ⟨p%13,by omega⟩
  rw [Triple,show b-2=b-↑(2:Nat) by omega,show b-1=b-↑(1:Nat) by omega,l,l,l.current]
  simpa only [ground,field,clock,Nat.mod_mod] using e

theorem Primed.atNine (h : Primed x b p) (e : p%13=9) :
    First x b 2 ↔ x (b+3)=false := by
  have a := remaining h.1 h.2 (n:=2) (by unfold delay;omega)
  have z : First x b 2 ↔ sense x b p=true :=
    ⟨a.2 (by omega) (by omega),a.1⟩
  simpa [sense,e,gate] using z

theorem Primed.predict (h : Primed x b p) (q : Quiet x b t) :
    First x b (t+2) ↔ marker x b t := by
  have w := h.wait q
  constructor
  · intro a
    have d := h.wait a.2
    have s : (p+(t+2))%13=11 := by
      apply Classical.byContradiction
      intro n
      exact (transition d.1 d.2 n).1 a.1
    have e : (p+t)%13=9 := by omega
    exact ⟨(triple_iff w.1).mpr e,(w.atNine e).mp ((from_now q).mp a)⟩
  rintro ⟨u,r⟩
  exact (from_now q).mpr ((w.atNine ((triple_iff w.1).mp u)).mpr r)

private theorem earliest (a : hit (run x t) b) : ∃ i≤t, First x b i := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases q : Quiet x b t
    · exact ⟨t,Nat.le_refl _,a,q⟩
    apply Classical.byContradiction
    intro u
    apply q
    intro i l v
    obtain ⟨j,e,f⟩ := ih i l v
    exact u ⟨j,by omega,f⟩

theorem Primed.onset (h : Primed x b p) (q : Quiet x b 2) (s : Nat) :
    Onset (marker x b) s ↔ First x b (s+2) := by
  constructor
  · intro m
    apply (h.predict _).mpr m.1
    intro i l e
    obtain ⟨j,v,f⟩ := earliest e
    have d : 2≤j := Nat.le_of_not_lt (fun a => q j a f.1)
    apply m.2 (j-2) (by omega)
    exact (h.predict (fun i r => f.2 i (by omega))).mp (by rwa [Nat.sub_add_cancel d])
  intro a
  refine ⟨(h.predict (fun i r => a.2 i (by omega))).mp a,?_⟩
  intro j l e
  have f := (h.predict (t:=j) (fun i r => a.2 i (by omega))).mpr e
  exact a.2 _ (by omega) f.1

theorem Primed.correct (h : Primed x b p) (q : Quiet x b 2) :
    (∃ t, marker x b t) ↔ ∃ t, hit (run x t) b := by
  constructor
  · rintro ⟨i,m⟩
    apply Classical.byContradiction
    intro r
    exact r ⟨i+2,((h.predict (t:=i) (fun j _ e => r ⟨j,e⟩)).mpr m).1⟩
  rintro ⟨_,v⟩
  obtain ⟨i,l,f⟩ := earliest v
  have d : 2≤i := Nat.le_of_not_lt (fun a => q i a f.1)
  exact ⟨i-2,((h.onset q _).mpr (by rwa [Nat.sub_add_cancel d])).1⟩

end Window
end Rule30.Coupler
