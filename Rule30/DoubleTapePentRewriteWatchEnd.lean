import Rule30.DoubleTapePentRewriteWatchRun

/-!
A finite sequence of reports, followed by the western stock. Every
stationary opening, including the last, uses exactly the same detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch.End
open Routing.Op
set_option Elab.async false

def stop (m : Nat) := lead 0 (3*m+1) Three.Finish.last

def path (m : Nat) : List Pass → Row
  | [] => stop m
  | p::ps => load m p (path m ps)

def row (m : Nat) (ps : List Pass) (q : Bool) : Row := fun j =>
  if j< -2 then path m ps (j+2) else Three.select (Three.seed 2) (label q) j

def duration (m : Nat) : List Pass → Nat
  | [] => 0
  | p::ps => wait m+p.period+duration m ps

def result : List Pass → Bool → Bool
  | [],q => q
  | p::ps,q => result ps (active (p.next q))

def fires (m : Nat) (ps : List Pass) (q : Bool) (t : Nat) :=
  ∃ us vs, ps=us++vs ∧ t=duration m us ∧ result us q=false

def fits (m : Nat) (ps : List Pass) := 0<m ∧
  ∀ p∈ps, 807+p.period≤1212*m ∧ ∀ b, (p.output b).val≤2

def Ready (m : Nat) (ps : List Pass) (x : Row) (q : Bool) :=
  Down x (path m ps) ∧ Opening x q

variable {m t d : Nat} {q : Bool} {x : Row} {ps us : List Pass} {p : Pass}

theorem start (m : Nat) (ps : List Pass) (q : Bool) : Ready m ps (row m ps q) q := by
  refine ⟨?_,label q,((Three.seed_ready 2).select (label q)).copy fun _ _ =>
    if_neg (by omega),by cases q <;> rfl⟩
  intro i hi
  rw [shift,row,if_pos (by omega),show i+ -2+2=i by omega]

theorem fits.tail (h : fits m (p::ps)) : fits m ps :=
  ⟨h.1,fun v a => h.2 v (List.mem_cons_of_mem _ a)⟩

theorem fits.bound (h : fits m (p::ps)) : 807+p.period≤1212*m := (h.2 p List.mem_cons_self).1

theorem fits.small (h : fits m (p::ps)) (b : Bool) : (p.output b).val≤2 :=
  (h.2 p List.mem_cons_self).2 b

theorem Ready.here (a : Ready m ps x q) :
    ∃ r, Three.Safe.Here (3*m) x r ∧ high r=q := by
  obtain ⟨r,b,e⟩ := a.2
  cases ps with
  | cons p ps => exact ⟨r,mark (m:=m) (y:=p.make (path m ps)) a.1 b,e⟩
  | nil =>
    have u : Pins Three.Finish.last 0 (fun _ => false) := fun _ lo hi => by omega
    have v := lead.pins 0 (3*m+1) u
    rw [lead.blank,Nat.add_zero] at v
    refine ⟨r,⟨?_,b⟩,e⟩
    intro i lo hi
    exact (a.1 i hi).trans ((v i lo hi).trans
      (Three.tape.prefix Three.Safe.word 0 (3*m+1) i lo hi).symm)

theorem Ready.launch (a : Ready m (p::ps) x q) :
    Down (run x (wait m)) (p.make (path m ps)) ∧ Signal (run x (wait m)) q := by
  obtain ⟨r,b,rfl⟩ := a.2
  have d := leave (m:=m) (y:=p.make (path m ps)) a.1 b
  exact ⟨d.1,sends d.2⟩

theorem Ready.step (a : Ready m (p::ps) x q) (h : fits m (p::ps)) :
    Ready m ps (run x (wait m+p.period)) (active (p.next q)) := by
  have d := Pass.send (p:=p) a.launch.1 a.launch.2
  rw [run_add]
  exact ⟨d.1,_,small d.2 (h.small _),high_trit _⟩

theorem Ready.consume (a : Ready m [] x q) :
    let y := run x (404*(3*m+1))
    Down y Three.Finish.last ∧ ∃ r, Three.Mode y r := by
  obtain ⟨r,b,_⟩ := a.2
  have e := lead.run (q:=r) (i:=0) (n:=3*m+1) (y:=Three.Finish.last) a.1 b
  exact ⟨e.1,_,e.2⟩

theorem Ready.once (a : Ready m [] x q) (pos : 0<m) (t : Nat) :
    (alarm m).fires (run x t) ↔ t=0 ∧ q=false := by
  obtain ⟨r,b,rfl⟩ := a.here
  by_cases z : t=0
  · subst t
    rw [alarm,show run x 0=x from rfl,b.hits]
    simp [high]
  refine ⟨fun u => False.elim ?_,fun e => (z e.1).elim⟩
  have f := Three.Safe.hit.mp u
  by_cases l : t≤404*(3*m)
  · exact z (b.gap f l)
  obtain ⟨g,s,k⟩ := a.consume
  rw [show 3*m=3*m-1+1 by omega] at f
  have e := Three.Report.End.force f
  rw [←run_add,show t+404=404*(3*m+1)+(t+404-404*(3*m+1)) by omega,run_add] at e
  exact Three.Finish.silent g k _ e

theorem Ready.no_early (a : Ready m ps (run x d) q) (lim : d≤1212*m) (lt : t<d) :
    ¬(alarm m).fires (run x t) := by
  intro e
  obtain ⟨_,b,_⟩ := a.here
  rw [show d=t+(d-t) by omega,run_add] at b
  have z := (Three.Safe.hit.mp e).gap b (by omega)
  omega

theorem fires_nil : fires m [] q t ↔ t=0 ∧ q=false := by
  simp [fires,duration,result]

theorem fires_cons : fires m (p::ps) q t ↔
    (t=0 ∧ q=false) ∨ ∃ k, t=wait m+p.period+k ∧ fires m ps (active (p.next q)) k := by
  constructor
  · rintro ⟨us,vs,e,u,v⟩
    cases us with
    | nil => exact .inl ⟨u,v⟩
    | cons w us =>
      obtain ⟨rfl,f⟩ := List.cons.inj e
      exact .inr ⟨duration m us,u,us,vs,f,rfl,v⟩
  rintro (⟨rfl,a⟩|⟨_,rfl,us,vs,e,rfl,a⟩)
  · exact ⟨[],p::ps,rfl,rfl,a⟩
  exact ⟨p::us,vs,by rw [e];rfl,rfl,a⟩

theorem Ready.report (a : Ready m ps x q) (h : fits m ps) (t : Nat) :
    (alarm m).fires (run x t) ↔ fires m ps q t := by
  induction ps generalizing x t q with
  | nil => rw [fires_nil];exact a.once h.1 _
  | cons p ps ih =>
    rw [fires_cons]
    have next := a.step h
    have bound := h.bound
    by_cases l : t<wait m+p.period
    · obtain ⟨r,b,rfl⟩ := a.here
      obtain ⟨_,e,_⟩ := next.here
      rw [alarm,b.exact e (by unfold wait;omega) l]
      have no : ¬∃ k, t=wait m+p.period+k ∧ fires m ps (active (p.next (high r))) k :=
        by rintro ⟨k,v,_⟩;omega
      rw [or_iff_left no]
      simp [high]
    have e := ih next h.tail (t-(wait m+p.period))
    rw [←run_add,Nat.add_sub_of_le (by omega : wait m+p.period≤t)] at e
    rw [e]
    constructor
    · exact fun v => .inr ⟨_,(Nat.add_sub_of_le (by omega)).symm,v⟩
    rintro (⟨v,_⟩|⟨k,u,v⟩)
    · unfold wait at l;omega
    rwa [show t-(wait m+p.period)=k by omega]

theorem report (h : fits m ps) (q : Bool) (t : Nat) :
    (alarm m).fires (run (row m ps q) t) ↔ fires m ps q t :=
  (start m ps q).report h t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch.End
