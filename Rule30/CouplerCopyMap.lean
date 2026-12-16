import Rule30.CouplerCopyPulse
import Rule30.CouplerCopyResult
import Rule30.WatchHeadCanalReturn

/-! Exact packet locations before and after the chosen head read.
On every missed copy even the finite road to the receiver is absent. -/
namespace Rule30.Coupler.Copy
set_option maxRecDepth 4096
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable (n : Nat) (b : Bool)

def links := (socket n).links
def station : Int := 41*↑(links n)

theorem selectedPanel : Panel (run (x n b) (tick n)) (station n) := by
  let q := socket n
  let v := input n b
  have p := q.panel v
  rw [mounted]
  change Panel (run (Copper.place (q.seed v) q.station) q.tick) (station n)
  have e : q.station+station n=q.port := by
    unfold station links Copper.GuardFork.Socket.station q
    omega
  constructor
  · intro i
    rw [Copper.translate,←Int.add_sub_assoc,e,p.1]
  intro i l
  rw [Copper.translate,←Int.add_assoc,←Int.add_assoc,e,p.2 _ l]

theorem allPanels (t : Nat) (i : Int) :
    Panel (run (x n b) t) i ↔ t=tick n ∧ i=station n := by
  refine ⟨fun h => Copper.uniquePanel h (selectedPanel n b),?_⟩
  intro h
  rw [h.1,h.2]
  exact selectedPanel n b

theorem allPulses (t : Nat) (i : Int) :
    Pulse (run (x n b) t) i ↔ b=false ∧
      ∃ m : Nat,t=tick n+(72+129*m) ∧ i=station n-41*↑m := by
  have e : station n+31=origin n := Int.add_comm _ _
  rw [complete (selectedPanel n b),e,contact]

theorem black (t : Nat) (a : t<tick n+72) (i : Int) :
    ¬ Pulse (run (x n b) t) i := by
  rw [allPulses]
  rintro ⟨_,m,l,_⟩
  omega

theorem past (t : Nat) (a : b=true ∨ t≤due n) :
    ∃ p, Lower (run (x n b) t) 0 p := by
  have c := (socket n).reserved
  have l := Coupler.downstream ((socket n).left (input n b))
    ((socket n).links-(socket n).tick)
  have h : Lower (x n b) 0 (4+((socket n).links-(socket n).tick)) := by
    rw [mounted]
    intro i
    rw [Copper.GuardFork.Socket.start,Copper.place,
      show (socket n).station+(0-↑i)=(socket n).west-
        41*↑((socket n).links-(socket n).tick:Nat)-↑i by
          unfold Copper.GuardFork.Socket.west Copper.GuardFork.Socket.station;omega,l]
  refine ⟨_,Coupler.rhythm h t ?_⟩
  intro r hr
  cases b
  · exact (announced n).1.2 _ (by simp at a;omega)
  exact silent n r

theorem finiteRoad (t z : Nat) (a : b=true ∨ t≤due n) :
    Return.Ready (run (x n b) t) z ↔ b=false ∧
      z≤links n ∧ t=tick n+(72+129*(links n-z)) := by
  constructor
  · intro h
    obtain ⟨_,l⟩ := past n b t a
    obtain ⟨u,m,r,v⟩ := (allPulses n b t _).mp (Return.launch l h)
    unfold station at v
    exact ⟨u,by omega,by omega⟩
  rintro ⟨u,l,r⟩
  have p := (allPulses n b t (41*↑z)).mpr
    ⟨u,links n-z,r,by unfold station;omega⟩
  exact ⟨fun i _ => p.1 i,p.2⟩

theorem missedRoad (m : Nat) (h : m<dropped n) (t : Nat)
    (p : t≤time n false (visit m+3)) (z : Nat) :
    ¬Return.Ready (run (x n false) t) z := by
  have g := incoming n false (i:=visit m+3) (by rw [←selected];unfold visit;omega)
  have e := later n
  rw [finiteRoad n false t z (.inr (by omega))]
  omega

end Rule30.Coupler.Copy
