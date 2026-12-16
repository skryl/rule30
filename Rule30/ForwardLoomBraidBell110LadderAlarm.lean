import Rule30.ForwardLoomBraidBell110LadderShare

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

variable {n k t : Nat} {east : Row}

theorem passing (s : Silent (board east) n) (l : t<period*(n+1)) :
    ¬mark (install n east) t := by
  by_cases b : t<period*n
  · rw [earlier _ _ (by omega)]
    cases n with
    | zero => omega
    | succ n => exact (initial _).absent (fun j g => s j (by omega)) b
  have p := (terminal s).quiet (t:=t-period*n) (by rw [Nat.mul_succ] at l;omega)
  rwa [←East.split,Nat.add_sub_of_le (by omega)] at p

theorem vertical (s : Silent (board east) n) (t : Nat) :
    mark (install n east) t ↔ t=due n ∧ probe (board east) n=true := by
  by_cases b : t<period*(n+1)
  · simp [passing s b,show t≠due n by unfold due;omega]
  have a := (released s).vertical (t-period*(n+1))
  rw [←East.split,Nat.add_sub_of_le (by omega)] at a
  rw [a,show t-period*(n+1)=1321 ↔ t=due n by unfold due;omega]

theorem horizontal (s : Silent (board east) n) (t : Nat) :
    alarm (install n east) t ↔ t=due n ∧ probe (board east) n=true := by
  constructor
  · exact fun h => (vertical s t).mp (Cert.implies h)
  rintro ⟨rfl,b⟩
  have a := released s
  rw [b] at a
  rw [alarm,due,run_add]
  exact a.shows

theorem first (g : Fires (board east) k) (l : k≤n) :
    First (mark (install n east)) (due k) ∧ First (alarm (install n east)) (due k) := by
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact ⟨⟨(vertical g.1 _).mpr ⟨rfl,g.2⟩,fun i b h => by
      have := ((vertical g.1 i).mp h).1;omega⟩,
      ⟨(horizontal g.1 _).mpr ⟨rfl,g.2⟩,fun i b h => by
      have := ((horizontal g.1 i).mp h).1;omega⟩⟩
  exact early g u

theorem none (s : Silent (board east) (n+1)) (t : Nat) :
    ¬mark (install n east) t ∧ ¬alarm (install n east) t := by
  have u : Silent (board east) n := fun j l => s j (by omega)
  have q : ¬mark (install n east) t := by
    rw [vertical u,s n (by omega)];simp
  exact ⟨q,fun a => q (Cert.implies a)⟩

theorem earliest (n : Nat) (east : Row) (t : Nat) :
    (First (mark (install n east)) t ↔ ∃j,j≤n ∧ Fires (board east) j ∧ t=due j) ∧
    (First (alarm (install n east)) t ↔ ∃j,j≤n ∧ Fires (board east) j ∧ t=due j) := by
  refine ⟨⟨fun a => ?_,?_⟩,⟨fun a => ?_,?_⟩⟩
  · rcases choice (board east) (n+1) with u|⟨j,l,b⟩
    · exact ((none u t).1 a.1).elim
    exact ⟨j,by omega,b,firstUnique a (first b (by omega)).1⟩
  · rintro ⟨j,l,b,rfl⟩
    exact (first b l).1
  · rcases choice (board east) (n+1) with u|⟨j,l,b⟩
    · exact ((none u t).2 a.1).elim
    exact ⟨j,by omega,b,firstUnique a (first b (by omega)).2⟩
  rintro ⟨j,l,b,rfl⟩
  exact (first b l).2

theorem eventually (n : Nat) (east : Row) :
    (∃t,alarm (install n east) t) ↔ ∃j,j≤n ∧ probe (board east) j=true := by
  rcases choice (board east) (n+1) with u|⟨j,l,b⟩
  · constructor
    · rintro ⟨t,m⟩
      exact ((none u t).2 m).elim
    rintro ⟨j,l,b⟩
    have z := u j (by omega)
    rw [b] at z
    exact Bool.noConfusion z
  exact ⟨fun _ => ⟨j,by omega,b.2⟩,fun _ => ⟨due j,(first b (n:=n) (by omega)).2.1⟩⟩

theorem monotone (l : k≤n) (h : ∃t,alarm (install k east) t) :
    ∃t,alarm (install n east) t := by
  obtain ⟨j,u,q⟩ := (eventually k east).mp h
  exact (eventually n east).mpr ⟨j,by omega,q⟩

theorem limit (east : Row) :
    (∃n t,alarm (install n east) t) ↔ ∃t,alarm (board east) t := by
  rw [(initial east).eventually]
  constructor
  · rintro ⟨n,v⟩
    obtain ⟨j,_,a⟩ := (eventually n east).mp v
    exact ⟨j,a⟩
  rintro ⟨j,a⟩
  exact ⟨j,(eventually j east).mpr ⟨j,Nat.le_refl _,a⟩⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
