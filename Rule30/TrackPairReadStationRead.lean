import Rule30.TrackPairReadStationClock

/-! Fixed sites 0 and 1 throughout. One retained Boolean. At each tick
the clock supplies a restart flag, an end flag and an optional pair of
expected bits. The clock uses only the fixed program and time. -/
namespace Rule30.TrackPairRead.Station
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

abbrev Pair := Bool × Bool

def read (x : Row) (t : Nat) : Pair := (run x t 0,run x t 1)

def ref (p : CTS.Program) (a t : Nat) : Pair :=
  let z := age p a
  let x := run (panel p).e.seed (z+t)
  (x (2*↑z),x (1+2*↑z))

def check (p : CTS.Program) (x : Row) (t : Nat) :=
  decide ((choice p (epoch p t)).map (fun a => ref p a t)=some (read x t))

def clean (p : CTS.Program) (x : Row) : Nat → Bool
  | 0 => false
  | t+1 => (decide (t=start p (epoch p t)) || clean p x t) && check p x t

def alarm (p : CTS.Program) (x : Row) (t : Nat) :=
  decide (t+1=64*start p (epoch p t)) && clean p x (t+1)

def last (p : CTS.Program) (e : Nat) := 64*start p e-1

theorem reference (p : CTS.Program) (a t : Nat) : ref p a t=read (row p a) t := by
  simp only [read,ref,orbit,Int.zero_add]

theorem window (p : CTS.Program) (x : Row) (e t : Nat)
    (l : start p e≤t) (h : t<64*start p e) :
    clean p x (t+1)=true ↔ ∀u,start p e≤u → u≤t → check p x u=true := by
  induction t with
  | zero => have := openAt p e;omega
  | succ t ih =>
    rw [clean,within l h,Bool.and_eq_true]
    by_cases b : t+1=start p e
    · simp only [b,decide_true,Bool.true_or,true_and]
      exact ⟨fun g u k d => by rwa [Nat.le_antisymm d k],fun g => g _ (by omega) (by omega)⟩
    rw [decide_eq_false b,Bool.false_or,ih (by omega) (by omega)]
    constructor
    · rintro ⟨g,y⟩ u k d
      by_cases f : u=t+1
      · rwa [f]
      exact g _ k (by omega)
    exact fun g => ⟨fun u k d => g u k (by omega),g _ l (by omega)⟩

theorem compare (p : CTS.Program) (x : Row) (e : Nat) :
    alarm p x (last p e)=true ↔
      ∃a,choice p e=some a ∧ agree (row p a) x (start p e) := by
  have u := openAt p e
  have l : start p e≤last p e := by unfold last;omega
  have h : last p e<64*start p e := by unfold last;omega
  have d : last p e+1=64*start p e := by unfold last;omega
  rw [alarm,within l h,decide_eq_true d,Bool.true_and,window p x e _ l h]
  constructor
  · intro g
    have v := g (start p e) (Nat.le_refl _) l
    rw [check,within (Nat.le_refl _) (by omega),decide_eq_true_eq] at v
    cases z : choice p e with
    | none => rw [z] at v;contradiction
    | some a =>
      refine ⟨a,rfl,fun t b c => ?_⟩
      have j := g t b (by omega)
      simpa only [check,within b c,z,decide_eq_true_eq,Option.map,
        Option.some.injEq,reference,read,Prod.mk.injEq] using j
  rintro ⟨a,z,f⟩ t b c
  have k : t<64*start p e := by omega
  simp only [check,within b k,z,decide_eq_true_eq,Option.map,Option.some.injEq,
    reference,read,Prod.mk.injEq]
  exact f t b k

theorem success (p : CTS.Program) (w : Word) (e : Nat) :
    alarm p ((code p).row w) (last p e)=true ↔
      trial p ((Queue.code p).row w) (Serial.proposal (label e)) := by
  rw [compare,encoded,←Control.keyOf,←named]
  constructor
  · rintro ⟨a,f,g⟩
    rw [←(identify p a _ _ (enough p e a f)).mp g]
    exact f
  exact fun f => ⟨_,f,fun _ _ _ => ⟨rfl,rfl⟩⟩

end Rule30.TrackPairRead.Station
