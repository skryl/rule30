import Rule30.WatchHeadCanalCascadeRoute

/-! The selector lies outside the original 16-cell sender.
All selector settings leave the source tape and local alarm unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
open Packet
open Meter.Thirteen.Two (Data)
open Meter.Thirteen.Link (bearing near)
open Meter.Thirteen
open Meter.Thirteen.Split (seed)

def Start (x : Row) (n : Nat) (p q : Data) :=
  Lower x (bearing n) 11 ∧ Has x (bearing n+1) 1623 (packed p q)

def source (n : Nat) (p q : Data) := lay (bearing n) 11 (packed p q)

def laps (n : Nat) (a : Bool) (q : Data) := Link.lap n+a.toNat+extra a q
def arrival (n : Nat) (a : Bool) (q : Data) :=
  21+1677*(n+1)+13*a.toNat+13*extra a q

variable {x : Row} {n : Nat} {p q : Data} {a : Bool}

theorem mounted (n : Nat) (p q : Data) : Start (source n p q) n p q :=
  ⟨lower _ _ _,fun i _ => (upper _ _ _ i).symm⟩

theorem Start.localRow (h : Start x n p q) : Split.Start (near x (bearing n)) p := by
  refine ⟨?_,?_⟩
  · intro i
    rw [near,show bearing n+(0-↑i)=bearing n-↑i by omega,h.1]
  have eq : packed p q%2^16=seed p := by
    rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  intro i l
  rw [near,show bearing n+(1+↑i)=bearing n+1+↑i by omega,←eq,
    Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact h.2 _ (by omega)

theorem Start.negative (h : Start x n (a,false) q) : Link.Quiet (run x) := by
  have low (i : Nat) : Lower (run x i) 41 (10+i) := by
    have v := ((h.localRow.waiting a).1 i).1
    rw [h.localRow.genuine,Link.nearRun] at v
    have k := Split.Line.moveLow (d:=bearing n) v
    have r : near (near (run x i) (bearing n)) (-(bearing n))=run x i := by
      funext j
      rw [near,near,show bearing n+(-bearing n+j)=j by omega]
    rw [r] at k
    exact Split.Line.lower41 k
  have sane (i : Nat) : Lower (run x i) 0 (11+i) ∧ ¬hit (run x i) 0 :=
    ⟨(low i).west.phase (by omega),(low i).behind⟩
  exact ⟨fun _ => Link.live (fun i _ => sane i) (Link.rest (low _)),
    fun _ => Link.rest (low _),fun _ => Cycle.dormant (fun i _ => (sane i).1 3)⟩

theorem Start.route (h : Start x n (a,true) q) :
    Route x (bearing n) (plan a q) := by
  have c := checked a q
  exact certify h.1 (fun i l => h.2 i (by omega)) c.1

theorem Start.approach (h : Start x n (a,true) q) :
    Link.FirstUp (run x) (laps n a q) ∧
      ∀i<Cycle.date (laps n a q),¬hit (run x i) 0 := by
  have e := checked a q
  have r := h.route.further (13*(n+1)-1-(plan a q).length)
  dsimp only at r
  rw [show bearing n-41*↑((plan a q).length+(13*(n+1)-1-(plan a q).length))=41 by
    unfold bearing;omega] at r
  have low : Lower x 41 10 := Split.Line.lower41 (n:=n) (t:=0) h.1
  exact Link.firstUp low r.1 r.2 (by unfold Cycle.date laps Link.lap;omega)

theorem Start.report (h : Start x n (a,true) q) : Link.Report (run x) (laps n a q) := by
  obtain ⟨v,f⟩ := h.approach
  exact Link.action (fun i l => ⟨v.1 i (by omega),f i l⟩) v.2.1 v.2.2 (fun i => run_add _ _ _)

theorem Start.miss (h : Start x n (a,true) q) : Cycle.Miss (run x) (arrival n a q) := by
  rw [show arrival n a q=Cycle.date (laps n a q)+13 by
    unfold arrival Cycle.date laps Link.lap;omega]
  exact h.report.2.2.2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
