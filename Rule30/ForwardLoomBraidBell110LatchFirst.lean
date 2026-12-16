import Rule30.ForwardLoomBraidBell110LatchSeries

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
def due (k : Nat) := period*(k+1)+1321

variable {x : Row} {k t : Nat}

theorem Live.absent (h : Live x .listen) (a : Silent x k) (l : t<period*(k+1)) : ¬mark x t := by
  induction k generalizing t with
  | zero => exact h.quiet (b:=false) (by simpa only [Nat.zero_add,Nat.mul_one] using l)
  | succ k ih =>
    by_cases b : t<period*(k+1)
    · exact ih (fun j g => a j (by omega)) b
    have v := h.waiting a
    have z := v.quiet (b:=false) (t:=t-period*(k+1)) (by rw [Nat.mul_succ] at l;omega)
    rw [←split,Nat.add_sub_of_le (by omega)] at z
    exact z

theorem Live.first (h : Live x .listen) (g : Fires x k) :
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
    exact fun f => by have := a.mp f;omega
  exact ⟨⟨Cert.implies q,p⟩,⟨q,fun u l f => p u l (Cert.implies f)⟩⟩

theorem Live.noSignal (h : Live x .listen) (g : Disarms x k) (t : Nat) :
    ¬mark x t ∧ ¬alarm x t := by
  have c : ¬mark x t := by
    by_cases b : t<period*(k+1)
    · exact h.absent g.1 b
    have q := ((h.off g).hushed (t-period*(k+1))).1
    rw [←East.split,Nat.add_sub_of_le (by omega)] at q
    exact q
  exact ⟨c,fun a => c (Cert.implies a)⟩

theorem choice (x : Row) (k : Nat) : Silent x k ∨ ∃j,j<k ∧ (Fires x j ∨ Disarms x j) := by
  induction k with
  | zero => exact .inl (by intro;omega)
  | succ k ih =>
    rcases ih with s|⟨j,l,a⟩
    · cases e : probe x k with
      | listen =>
        left
        intro j l
        by_cases b : j=k
        · subst j;exact e
        exact s j (by omega)
      | ring => exact .inr ⟨k,by omega,.inl ⟨s,e⟩⟩
      | sleep => exact .inr ⟨k,by omega,.inr ⟨s,e⟩⟩
    exact .inr ⟨j,by omega,a⟩

theorem firstOf (h : Live x .listen) (g : mark x t) : ∃j,Fires x j := by
  rcases choice x (t+1) with a|⟨j,_,s⟩
  · exact (h.absent a (by unfold period;omega) g).elim
  rcases s with f|d
  · exact ⟨j,f⟩
  exact ((h.noSignal d t).1 g).elim

theorem Live.earliest (h : Live x .listen) (t : Nat) :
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

theorem Live.eventually (h : Live x .listen) :
    (∃t,alarm x t) ↔ ∃k,Fires x k := by
  constructor
  · rintro ⟨t,b⟩
    exact firstOf h (Cert.implies b)
  rintro ⟨k,a⟩
  exact ⟨due k,(h.first a).2.1⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
