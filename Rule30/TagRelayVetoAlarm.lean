import Rule30.TagRelayVetoControl

/-! One stationary detector remembers which phase-four head was
deleted, even when the surviving source queues are identical. -/
namespace Rule30.TagRelay.Veto
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass.Siren (after)
open QueueVeto
open Head (triple)

def Loaded (x : Row) (r s : Nat) (a b : Bool) :=
  Radix.Station.Ready x (program r s) 0 (triple a b true)

def hit (r s : Nat) (a b : Bool) (t : Nat) :=
  ∃m,t=anchor m ∧ trial r s<m ∧ alert a b=true

def endTime (r s : Nat) := period*done r s

variable {x y : Row} {r s k t : Nat} {a b : Bool}

theorem stateAt (r s : Nat) (a b : Bool) (k : Nat) :
    state (Radix.Station.maps (program r s)) 0 (triple a b true) k=reg r s a b k := by
  induction k with
  | zero => rw [reg,if_pos (Nat.zero_le _)];rfl
  | succ k ih =>
    rw [state,ih,Nat.zero_add]
    exact (trace r s a b k).2

theorem Loaded.turn (g : Loaded x r s a b) (k : Nat) :
    Radix.Station.Ready (Home.orbit x k) (program r s) k (reg r s a b k) := by
  have h := Radix.Station.Ready.after g k
  rw [stateAt,Nat.zero_add] at h
  exact h

theorem Loaded.read (g : Loaded x r s a b) (k : Nat) :
    Stock.pin x k=head (after (beginAt r s a b) k) := by
  rw [Stock.pin,run_add,←(trace r s a b k).1]
  exact (gate r s k).pin (g.turn k).round

theorem Loaded.spatial (g : Loaded x r s a b) (t : Nat) :
    detector.fires (run x t) ↔ hit r s a b t := by
  simp only [Radix.Station.Ready.spatial g,hit,stateAt,flagged]

theorem Loaded.temporal (g : Loaded x r s a b) (t : Nat) :
    found x t ↔ hit r s a b t := by
  simp only [Radix.Station.Ready.vertical g,hit,stateAt,flagged]

theorem source_iff (r s : Nat) (a b : Bool) :
    Halts CTS.next p.marked (beginAt r s a b) ↔ alert a b=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ((detected r s a b n).mp h).2
  exact fun h => ⟨trial r s,(detected _ _ _ _ _).mpr ⟨rfl,h⟩⟩

theorem Loaded.correct (g : Loaded x r s a b) :
    Halts CTS.next p.marked (beginAt r s a b) ↔ detector.eventually x := by
  rw [source_iff]
  constructor
  · exact fun h => ⟨anchor (done r s),(g.spatial _).mpr ⟨_,rfl,Nat.lt_succ_self _,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨_,_,_,e⟩ := (g.spatial _).mp h
  exact e

theorem Loaded.afterEnd (g : Loaded x r s a b) (t : Nat) :
    detector.fires (run x (endTime r s+t)) ↔ (∃m,t=anchor m) ∧ alert a b=true := by
  rw [g.spatial]
  constructor
  · rintro ⟨m,l,u,v⟩
    exact ⟨⟨m-done r s,by unfold endTime done anchor period at *;omega⟩,v⟩
  rintro ⟨⟨m,rfl⟩,u⟩
  exact ⟨done r s+m,by unfold endTime anchor period;omega,by unfold done;omega,u⟩

/-- Starting at any instant after the deletion, search a single
complete period for a vertical word. It can start on the first tick. -/
theorem Loaded.restart (g : Loaded x r s a b) (t : Nat) (l : endTime r s≤t) :
    Halts CTS.next p.marked (beginAt r s a b) ↔
      ∃d,d<period ∧ found (run x t) d := by
  rw [source_iff]
  constructor
  · intro v
    let k := (t+(period-966))/period
    have u : t≤anchor k ∧ anchor k<t+period ∧ trial r s<k := by
      unfold k endTime done anchor period at *
      omega
    refine ⟨anchor k-t,by omega,?_⟩
    intro j h
    rw [←run_add,←Nat.add_assoc,Nat.add_sub_of_le u.1]
    exact ((g.temporal _).mpr ⟨k,rfl,u.2.2,v⟩) j h
  rintro ⟨d,_,f⟩
  have w : found x (t+d) := by
    intro z e
    rw [Nat.add_assoc,run_add]
    exact f z e
  obtain ⟨_,_,_,v⟩ := (g.temporal _).mp w
  exact v

theorem differs (u : Loaded x r s true false) (v : Loaded y r s false true) (t : Nat) :
    run x t sensor≠run y t sensor ↔ ∃m,trial r s<m ∧ t=mark m := by
  rw [Radix.Station.Ready.compare u v,stateAt,stateAt]
  have quiet : reg r s true false (t/period)≠4 := by rw [ne_eq,flagged];simp [alert]
  have loud : reg r s false true (t/period)=4 ↔ trial r s<t/period := by rw [flagged];simp [alert]
  simp [quiet,loud]
  constructor
  · rintro ⟨h,b⟩
    exact ⟨t/period,b,by unfold mark period at *;omega⟩
  rintro ⟨m,b,rfl⟩
  unfold mark period
  omega

theorem family (r s : Nat) :
    ∃e : Encoding,∀a b : Bool,
      let x := e.row [a,b,true]
      Loaded x r s a b ∧
      (∀k,Stock.pin x k=head (after (beginAt r s a b) k)) ∧
      (∀t,detector.fires (run x t) ↔ hit r s a b t) ∧
      (∀t,found x t ↔ hit r s a b t) ∧
      (Halts CTS.next p.marked (beginAt r s a b) ↔ detector.eventually x) := by
  obtain ⟨e,w⟩ := Radix.Station.periodic (cyclic r s)
  have g (a b : Bool) : Loaded (e.row [a,b,true]) r s a b := w [a,b,true]
  exact ⟨e,fun a b =>
    ⟨g a b,(g a b).read,(g a b).spatial,(g a b).temporal,(g a b).correct⟩⟩

end Rule30.TagRelay.Veto
