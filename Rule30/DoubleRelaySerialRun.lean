import Rule30.DoubleRelaySerialTrack

/-!
The finite encoding depends on the two appendants. Both choices
share the entire western input and differ at just one seed site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial

def encoder (d : Data) :=
  Stream.compile (script d) 1 (turns d) (fun w => initialBit (w.headD false))

theorem repeats (d : Data) : Stream.Repeats (script d) 1 (turns d) := by
  refine ⟨by unfold turns;omega,?_⟩
  rintro (_|i) h
  · omega
  have e : atPhase d (i+turns d)=atPhase d i := by simp [atPhase]
  rw [show i+1+turns d=i+turns d+1 by omega,script,script,operation,operation]
  simp only [step,e]

theorem built (d : Data) (b : Bool) : (encoder d).row [b,true]=input d b := by
  rw [encoder,(repeats _).built];rfl

theorem bound (d : Data) (b : Bool) :
    let t := 6566*(1+turns d)
    ((encoder d).data [b,true]).length+(encoder d).left.bits.length≤2+t+44+2^(2*t) := by
  have h := Stream.budget (script d) 1 (turns d)
    (fun w => initialBit (w.headD false)) [b,true]
  dsimp only at h
  rw [(regular _).clock] at h
  exact h

theorem single (d : Data) (j : Int) :
    input d false j≠input d true j ↔ j= -2 := Stream.single _ _

theorem written (d : Data) (b : Bool) (n : Nat) :
    Gate d n (run (input d b) (writeTime n)) (result d b n) := by
  have h := track d b n
  rwa [Nat.zero_add,←run_add,Nat.add_comm] at h

theorem received (d : Data) (b : Bool) (n : Nat) :
    let x := input d b
    let u := (queue d b n).headD false
    run x (writeTime n) (-301)=u ∧
    Pent.read (run x (returnTime n))=result d b n ∧
    head (run x (returnTime n))=u := by
  have h := written d b n
  dsimp only
  rw [←(decoded _ _ _).2,show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,
    run_add]
  exact ⟨h.raw,h.arrival.2.readout,h.station⟩

theorem commonLower (d : Data) (n : Nat) (j : Int) (l : j< -2) :
    run (input d false) (returnTime n) j=run (input d true) (returnTime n) j := by
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,run_add,run_add]
  exact (written d false n).common (written d true n) _ l

theorem startup (d : Data) (b : Bool) (q : State) {t : Nat} (u : t<663) :
    ¬(alarm q).fires (run (input d b) t) := by
  have g := (loaded d b).seen
  rw [←run_add] at g
  exact fun f => absurd ((g.window (by omega) (by omega)).mp f).1 (by omega)

theorem events (d : Data) (b : Bool) (q : State) (t : Nat) :
    (alarm q).fires (run (input d b) t) ↔ ∃ n, t=seenTime n ∧ result d b n=q := by
  by_cases e : t<663
  · exact iff_of_false (startup _ _ _ e) (by rintro ⟨n,z,_⟩;unfold seenTime at z;omega)
  rw [show t=663+(t-663) by omega,run_add,(track _ _).events]
  unfold seenTime
  exact ⟨fun ⟨n,u,v⟩ => ⟨n,by omega,v⟩,fun ⟨n,u,v⟩ => ⟨n,by omega,v⟩⟩

theorem heads (d : Data) (b c : Bool) (t : Nat) :
    reports c (run (input d b) t) ↔ ∃ n, t=seenTime n ∧ (queue d b n).head?=some c := by
  by_cases e : t<663
  · refine iff_of_false ?_ (by rintro ⟨n,z,_⟩;unfold seenTime at z;omega)
    exact fun ⟨_,_,_,g⟩ => startup d b _ e g
  rw [show t=663+(t-663) by omega,run_add,(track _ _).report]
  unfold seenTime
  exact ⟨fun ⟨n,u,v⟩ => ⟨n,by omega,v⟩,fun ⟨n,u,v⟩ => ⟨n,by omega,v⟩⟩

theorem stops (d : Data) (b : Bool) (t : Nat) :
    emptyAlarm.fires (run (input d b) t) ↔ b=false ∧ ∃ n, t=seenTime (short d+n) := by
  rw [emptyAlarm,events]
  constructor
  · rintro ⟨j,e,v⟩
    obtain ⟨a,g⟩ := (exhausted _ _ _).mp v
    exact ⟨a,j-short d,by rwa [Nat.add_sub_of_le g]⟩
  rintro ⟨a,n,e⟩
  exact ⟨_,e,(exhausted _ _ _).mpr ⟨a,by omega⟩⟩

theorem fifo (d : Data) (b : Bool) :
    List.ofFn (fun j : Fin (block d b).length =>
      head (run (input d b) (returnTime (j.val+2))))=block d b := by
  have g (j : Nat) : returnTime (j+2)=663+(6566*(j+2)+5903) := by unfold returnTime;omega
  apply List.ext_getElem (by simp)
  intro j _ l
  rw [List.getElem_ofFn,g,run_add]
  exact ((track d b).letters j l).2.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial
