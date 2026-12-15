import Rule30.CompassBellCrestGrowthRange

/-!
A family of tables with arbitrarily large appendants. The effective
patch and the comparison gaps are linear in q at fixed input length.
The same detector works for every table and input. The length of a
productive silent queue is unbounded, but its data can be compressed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare.Relay (copies count)

theorem certificate :
    ∃ d : Detector, ∀ q : Nat, ∃ e : Encoding,
      ∃ s : Simulation (@CTS.next (program q)) (target q).marked d,
      (∀ w, s.Rel (CTS.initial (program q) w) (e.row w)) ∧
      (∀ {a b x}, s.Rel a x → s.Rel b x → a=b) ∧
      (∀ {a x}, s.Rel a x → (d.fires x ↔ (target q).marked a)) ∧
      (∀ w, d.eventually (e.row w) ↔
        Halts CTS.next (target q).marked (CTS.initial (program q) w)) :=
  ⟨Ribbon.trigger,fun q =>
    ⟨code q,sim q,initial q,fun a b => functional a b,fun a => immediate a,localized q⟩⟩

theorem range (q : Nat) (g : 0<q) (m : Nat) :
    let v := copies (m+1)
    let w := fun i => input i (m-i)
    (∀ j, Active q (state q v j)) ∧
    (∀ b, ∃ j, b<(state q v j).tape.length) ∧
    ¬Ribbon.trigger.eventually ((code q).row v) ∧
    (∀ i≤m, (w i).length=v.length ∧
      Hit q (w i) (3*(m+1+i*(q+1))+1) ∧
      Early.First ((code q).row (w i)) 9 (11+286*((m+1+i)*(q+1)))) := by
  refine ⟨live q m,unbounded q g m,silent q m,?_⟩
  intro i h
  have e := (produced q i (m-i)).1
  have f := marked q i (m-i)
  rw [command,show i+1+(m-i)=m+1 by omega] at e
  rw [date,show i+1+(m-i)=m+1 by omega] at f
  exact ⟨by rw [letters,count];omega,e,f⟩

theorem fullRow {q : Nat} (g : 0<q) (m : Nat) (b : Nat) :
    ∃ t s, (sim q).Rel s (run ((code q).row (copies (m+1))) t) ∧
      b<s.tape.length ∧ ¬Ribbon.trigger.fires (run ((code q).row (copies (m+1))) t) := by
  obtain ⟨j,u⟩ := unbounded q g m b
  have h : Before q (copies (m+1)) j := fun k _ => (live q m k).2
  exact ⟨time q _ j,_,⟨_,j,h,rfl,rfl⟩,u,fun v => silent q m ⟨_,v⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
