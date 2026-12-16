import Rule30.ForwardLoomBraidBell110EastAlarm

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Cert (detector)

def due (k : Nat) := period*(k+1)+1321
def First (p : Nat → Prop) (t : Nat) := p t ∧ ∀u,u<t → ¬p u
def alarm (x : Row) (t : Nat) := detector.fires (run x t)

variable {x : Row} {k t : Nat}

theorem split (x : Row) (k t : Nat) :
    mark x (k+t) ↔ mark (run x k) t := by
  apply forall_congr'
  intro i
  change run x (k+t+i.val) sensor=_ ↔ run (run x k) (t+i.val) _=_
  rw [←run_add,Nat.add_assoc]

theorem Live.absent (h : Live x true) (a : Silent x k) (l : t<period*(k+1)) : ¬mark x t := by
  induction k generalizing t with
  | zero => exact h.quiet (by simpa only [Nat.zero_add,Nat.mul_one] using l)
  | succ k ih =>
    by_cases b : t<period*(k+1)
    · exact ih (fun j g => a j (by omega)) b
    have v := h.waiting a
    have z := v.quiet (t:=t-period*(k+1)) (by rw [Nat.mul_succ] at l;omega)
    rw [←split,Nat.add_sub_of_le (by omega)] at z
    exact z

theorem Live.first (h : Live x true) (g : Fires x k) :
    First (mark x) (due k) ∧ First (alarm x) (due k) := by
  have r := h.hit g
  have q : alarm x (due k) := by
    rw [alarm,due,run_add]
    exact r.shows
  have p (u : Nat) (l : u<due k) : ¬mark x u := by
    by_cases v : u<period*(k+1)
    · exact h.absent g.1 v
    unfold due at l
    have a := r.early (t:=u-period*(k+1)) (by omega)
    rw [←split,Nat.add_sub_of_le (by omega)] at a
    exact fun f => by have := (a.mp f).1;omega
  exact ⟨⟨Cert.implies q,p⟩,⟨q,fun u l f => p u l (Cert.implies f)⟩⟩

theorem choice (x : Row) (k : Nat) : Silent x k ∨ ∃j,j<k ∧ Fires x j := by
  induction k with
  | zero => exact .inl (by intro;omega)
  | succ k ih =>
    rcases ih with s|⟨j,l,a⟩
    · cases e : probe x k with
      | false =>
        left
        intro j l
        by_cases b : j=k
        · subst j;exact e
        exact s j (by omega)
      | true => exact .inr ⟨k,by omega,s,e⟩
    exact .inr ⟨j,by omega,a⟩

theorem firstOf (h : Live x true) (g : mark x t) : ∃j,Fires x j := by
  rcases choice x (t+1) with a|⟨j,_,s⟩
  · exact (h.absent a (by unfold period;omega) g).elim
  exact ⟨j,s⟩

theorem firstUnique {p : Nat → Prop} {s : Nat} (a : First p t) (b : First p s) : t=s := by
  rcases Nat.lt_trichotomy t s with l|l|l
  · exact (b.2 _ l a.1).elim
  · exact l
  exact (a.2 _ l b.1).elim

theorem Live.earliest (h : Live x true) (t : Nat) :
    (First (mark x) t ↔ ∃j,Fires x j ∧ t=due j) ∧
    (First (alarm x) t ↔ ∃j,Fires x j ∧ t=due j) := by
  refine ⟨⟨fun a => ?_,?_⟩,⟨fun a => ?_,?_⟩⟩
  · obtain ⟨j,b⟩ := firstOf h a.1
    exact ⟨j,b,firstUnique a (h.first b).1⟩
  · rintro ⟨j,b,rfl⟩
    exact (h.first b).1
  · obtain ⟨j,b⟩ := firstOf h (Cert.implies a.1)
    exact ⟨j,b,firstUnique a (h.first b).2⟩
  rintro ⟨j,b,rfl⟩
  exact (h.first b).2

theorem Live.eventually (h : Live x true) :
    (∃t,alarm x t) ↔ ∃k,probe x k=true := by
  constructor
  · rintro ⟨t,b⟩
    obtain ⟨j,a⟩ := firstOf h (Cert.implies b)
    exact ⟨j,a.2⟩
  rintro ⟨k,a⟩
  rcases choice x (k+1) with g|⟨j,_,v⟩
  · have := g k (by omega)
    rw [a] at this
    exact Bool.noConfusion this
  exact ⟨due j,(h.first v).2.1⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East
