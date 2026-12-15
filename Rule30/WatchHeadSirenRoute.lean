import Rule30.WatchHeadSirenWire

/-! A sufficient interface for the remaining physical connection. Its hypotheses are open for general cyclic tags. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
open Siren (target)
open Watched (alarm)
open Mount (time)
variable {p : Target} {w : Word} {m : Board p w}

/-- A standby certificate comes from the preceding round or the
six-tick shield. It requires no reading at the enabled input cell. -/
def Standby (x : Row) (n : Nat) :=
  (∃ s v,n=s+10 ∧ run x s=receiver v ∧ header v ∧ v.testBit 1=true) ∨
  (∃ s v,n=s+6 ∧ run x s=waiting v ∧ v%16=4)

theorem standby {x : Row} {n : Nat} (h : Standby x n) : run x n 2=true := by
  rcases h with ⟨s,v,rfl,e,a,b⟩|⟨s,v,rfl,e,a⟩
  · rw [run_add,e,(miss a b).1.eq]
    exact (miss a b).2.2
  have g : v.testBit 0=false := by rw [Nat.testBit_zero,decide_eq_false (by omega)]
  rw [run_add,e,show run (waiting v) 6=receiver (Watched.Control.act 5 v) from
    (Watched.Control.jump [] _ g).eq]
  exact (shield _ a).2

/-- A route must explain all enabled apertures up to the first
report and offer an enabled arrival for the first generated flag.
Neither obligation can be established by scheduling an external probe. -/
structure Route (m : Board p w) : Prop where
  safety : ∀ n, quiet m.x n → enable (run m.x n) →
    Standby m.x n ∨ ∃ i k t d, Link m i k t d ∧ n=time (p:=(target p).prog) t+d
  delivery : ∀ r, Siren.First p (CTS.initial p.prog w) r → ∃ k t d, Link m (4*r) k t d

theorem authentic (r : Route m) (a : awake m.x) {n : Nat}
    (g : Watched.Control.First m.x n) :
    ∃ i k t d, Link m i k t d ∧ m.sensor k t=false ∧
      n=time (p:=(target p).prog) t+d+length (run m.x (time (p:=(target p).prog) t+d) (-4)) := by
  obtain ⟨u,l,z,e⟩ := prompt a g
  have h : quiet m.x u := fun t v => g.2 _ (by omega)
  rcases r.safety _ h z.1 with c|⟨i,k,t,d,b,rfl⟩
  · exact False.elim (Bool.false_ne_true (z.2.symm.trans (standby c)))
  exact ⟨_,_,_,_,b,(m.send b.2.1).symm.trans z.2,e⟩

theorem detected (r : Route m) (a : awake m.x) :
    alarm.eventually m.x ↔ Halts CTS.next p.marked (CTS.initial p.prog w) := by
  constructor
  · intro h
    obtain ⟨_,s⟩ := firstProof h
    obtain ⟨i,k,t,_,j,b,_⟩ := authentic r a s
    exact (emitted m).mpr ⟨i,k,t,j.1,b⟩
  intro h
  obtain ⟨i,f⟩ := (Siren.earliest ..).mp h
  obtain ⟨k,t,d,z⟩ := r.delivery _ f
  obtain ⟨u,_,e,v,_,_⟩ := Siren.generated p w i f
  apply (response a).mpr
  refine ⟨_,(delivered z).mpr ?_⟩
  unfold current
  rw [Siren.Output,e]
  exact v

theorem stationary {k : Word → Nat} {u : Word → Word}
    (h : ∀ w, Route (recorder p k u w)) (w : Word) :
    alarm.eventually ((stationCode p k u).row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w) := by
  rw [installed]
  exact detected (h w) (awakeAt ..)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
