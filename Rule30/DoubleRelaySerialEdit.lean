import Rule30.DoubleRelaySerialSimulation

/-!
An intervention in any generated 11 reverses its head without
changing the waiting 1. The new path serializes V alone under
the unchanged instructions and then exhausts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial

def date (d : Data) (k : Nat) := writeTime (k*turns d)
def fresh (d : Data) (k : Nat) := run (input d true) (date d k)
def edited (d : Data) (k t : Nat) := splice (input d true) (date d k) t

theorem generated (d : Data) (k : Nat) :
    Gate d (k*turns d) (fresh d k) (pending true) := by
  have e : result d true (k*turns d)=pending true := by
    simp [result,atPhase,Nat.mul_mod_left,labelAt]
  rw [←e]
  exact written _ _ _

theorem moved (d : Data) (k : Nat) :
    Gate d (k*turns d) (flip (fresh d k)) (pending false) :=
  (generated d k).switch

theorem both (d : Data) (k : Nat) :
    (sim d).Rel (CTS.initial (tag d) [true,true]) (fresh d k) ∧
    (sim d).Rel (CTS.initial (tag d) [false,true]) (flip (fresh d k)) :=
  ⟨(generated d k).start,(moved d k).start⟩

theorem unchanged (d : Data) (k n : Nat) (j : Int) (l : j< -2) :
    run (fresh d k) (6566*n+5903) j=run (flip (fresh d k)) (6566*n+5903) j :=
  (generated d k).track.shared (moved d k).track n j l

theorem altered (d : Data) (k : Nat) :
    (∀ j, flip (fresh d k) j≠fresh d k j ↔ j= -301) ∧
    head (run (fresh d k) 5903)=true ∧ head (run (flip (fresh d k)) 5903)=false ∧
    List.ofFn (fun j : Fin (d.w++lastWord d).length =>
      head (run (fresh d k) (6566*(j.val+2)+5903)))=d.w++lastWord d ∧
    List.ofFn (fun j : Fin (lastWord d).length =>
      head (run (flip (fresh d k)) (6566*(j.val+2)+5903)))=lastWord d :=
  ⟨one _,(generated d k).station,(moved d k).station,
    (generated d k).track.readback,(moved d k).track.readback⟩

theorem editEvents (d : Data) (k : Nat) (q : State) (t : Nat) :
    (alarm q).fires (edited d k t) ↔
      (∃ n<k*turns d,t=seenTime n ∧ result d true n=q) ∨
      ∃ n,t=seenTime (k*turns d+n) ∧ result d false n=q := by
  rw [edited,splice]
  split
  · rename_i u
    rw [events]
    unfold date writeTime at u
    unfold seenTime
    constructor
    · rintro ⟨n,e,v⟩
      exact .inl ⟨n,by omega,e,v⟩
    rintro (⟨n,_,e,v⟩|⟨n,e,v⟩)
    · exact ⟨n,e,v⟩
    omega
  rename_i u
  change (alarm q).fires (run (flip (fresh d k)) (t-date d k)) ↔ _
  rw [(moved d k).track.events]
  unfold date writeTime at *
  unfold seenTime
  constructor
  · rintro ⟨n,e,v⟩
    exact .inr ⟨n,by omega,v⟩
  rintro (⟨n,_,e,v⟩|⟨n,e,v⟩)
  · omega
  exact ⟨n,by omega,v⟩

theorem editStops (d : Data) (k t : Nat) :
    emptyAlarm.fires (edited d k t) ↔ ∃ n, t=seenTime (k*turns d+short d+n) := by
  rw [emptyAlarm,editEvents]
  constructor
  · rintro (⟨n,_,_,v⟩|⟨n,e,v⟩)
    · exact absurd ((exhausted _ _ _).mp v).1 (by decide)
    have l := ((exhausted _ _ _).mp v).2
    exact ⟨n-short d,by rwa [Nat.add_assoc,Nat.add_sub_of_le l]⟩
  rintro ⟨n,e⟩
  rw [Nat.add_assoc] at e
  exact .inr ⟨short d+n,e,(exhausted _ _ _).mpr ⟨rfl,by omega⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial
