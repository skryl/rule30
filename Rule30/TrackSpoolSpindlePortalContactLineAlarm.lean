import Rule30.TrackSpoolSpindlePortalContactLine

/-!
A fixed word on the moving ray detects the first interruption.
A zero prefix of constant length prevents startup false positives.
Silence on the empty array is for all time. Later signals after the
first interruption need not have this semantics.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact.Line
variable {w : Tape} {d i : Nat}

def padding := begin+2
def padded (w : Tape) : Tape := fun i=>if i<padding then false else w (i-padding)
def host (a : Bool) (w : Tape) := board a (padded w)
def alarm (x : Row) (t : Nat) : Prop :=
  (∀r,r<padding → mark x (t+r)=false) ∧ mark x (t+padding)=true

theorem stretch (h : Zero w d) : Zero (padded w) (padding+d) := by
  intro k l
  rw [padded]
  split
  · rfl
  exact h _ (by omega)

theorem touch (a : Bool) (h : Zero w d) (l : i≤padding+d) :
    mark (host a w) (padding+i)=padded w i := by
  rw [host,show padding+i=begin+(i+2) by unfold padding;omega]
  exact read a (fun j p=>stretch h j (by omega))

theorem firstHigh (a : Bool) (h : Zero w d) (e : w d=true) :
    (∀t,t<padding+d → ¬alarm (host a w) t) ∧ alarm (host a w) (padding+d) := by
  have p := stretch h
  refine ⟨?_,?_,?_⟩
  · intro t l u
    have q := u.2
    rw [Nat.add_comm,touch a h (by omega),p _ l] at q
    contradiction
  · intro r l
    rw [Nat.add_assoc,touch a h (by omega),p _ (by omega)]
  rw [Nat.add_comm _ padding,touch a h (by omega),padded,if_neg (by omega),
    Nat.add_sub_cancel_left,e]

def trail (a : Bool) (w : Tape) (r : Nat) :=
  Rule30.run (host a w) (begin+(r+2)) (↑begin-1-↑r)

theorem firstOn (a : Bool) (h : Zero w d) (e : w d=true) :
    (∀r,r<padding+d → mark (host a w) (padding+r)=false) ∧
    mark (host a w) (padding+(padding+d))=true ∧
    (∀r,r≤padding+d → trail false w r≠trail true w r) ∧
    ∀r,padding+d<r → trail false w r=trail true w r := by
  have p := stretch h
  refine ⟨fun r l=>(touch a h (by omega)).trans (p _ l),?_,?_,?_⟩
  · rw [touch a h (by omega),padded,if_neg (by omega),Nat.add_sub_cancel_left,e]
  · intro r l
    exact (route (padded w) r).2 (fun i t=>p i (by omega))
  intro r l
  apply Classical.byContradiction; intro u
  have q := (route (padded w) r).1 u
  have v := q (padding+d) l
  rw [padded,if_neg (by omega),Nat.add_sub_cancel_left,e] at v
  contradiction

theorem silent (a : Bool) (h : ∀d,w d=false) (t : Nat) : ¬alarm (host a w) t := by
  intro u
  have p : Zero w (t+1) := fun i _=>h i
  have q := u.2
  rw [Nat.add_comm,touch a p (by omega),stretch p _ (by omega)] at q
  contradiction

theorem detects (a : Bool) (w : Tape) :
    (∃t,alarm (host a w) t) ↔ ∃d,w d=true := by
  constructor
  · rintro ⟨t,f⟩
    apply Classical.byContradiction; intro q
    have z : ∀d,w d=false := by
      intro d
      cases e : w d
      · rfl
      exact False.elim (q ⟨d,e⟩)
    exact silent a z t f
  rintro ⟨d,e⟩
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : Zero w d
    · exact ⟨_,(firstHigh a h e).2⟩
    have p : ∃j,j<d ∧ w j=true := by
      apply Classical.byContradiction; intro l
      refine h (fun j g=>?_)
      cases u : w j
      · rfl
      exact False.elim (l ⟨j,g,u⟩)
    obtain ⟨j,u,t⟩ := p
    exact ih j u t

end Contact.Line

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
