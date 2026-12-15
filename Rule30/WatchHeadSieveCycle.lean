import Rule30.WatchHeadSieveLift

/-! A stationary five-cell receiver two sites below the four-cell flag.
The upper word starts at site 27. Its low bit after fifteen updates
decides whether the receiver trips or completes another full round. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (clock build)

def raw : Detector := ⟨22,[true,false,true,false,false],by decide⟩

theorem reading (v : Watched.Control.Rail) (x : Nat) :
    raw.fires (build v x) ↔ detected x=true := by
  have marks : raw.fires (build v x) ↔
      build v x 22=true ∧ build v x 23=false ∧ build v x 24=true ∧
      build v x 25=false ∧ build v x 26=false := by
    constructor
    · intro h
      exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩,h ⟨4,by decide⟩⟩
    rintro ⟨a,b,c,d,e⟩ ⟨i,hi⟩
    change i<5 at hi
    match i with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | 3 => exact d
    | 4 => exact e
    | _+5 => omega
  rw [marks,show (22:Int)=1+↑(21:Nat) by decide,show (23:Int)=1+↑(22:Nat) by decide,
    show (24:Int)=1+↑(23:Nat) by decide,show (25:Int)=1+↑(24:Nat) by decide,
    show (26:Int)=1+↑(25:Nat) by decide]
  simp only [Watched.Control.right,detected,Bool.and_eq_true,Bool.not_eq_true',and_assoc]

def whole (z : Nat) : Nat → Nat
  | 0 => seed z
  | t+1 => Watched.tick (clock t) (whole z t)

def upper (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => Watched.tick (pulse t) (upper z t)

def gate (z : Nat) := (upper z 15).testBit 0
def update (z : Nat) := upper z 20

theorem strip (c : Bool) (x : Nat) :
    Watched.tick c x >>> 26=Watched.tick (x.testBit 25) (x >>> 26) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_shiftRight,show 26+0=25+1 by decide,Watched.tick_next,Watched.tick_zero,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  | succ i =>
    rw [Nat.testBit_shiftRight,←Nat.add_assoc,Watched.tick_next,Watched.tick_next,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_assoc,Nat.add_assoc]

theorem stage {z : Nat} (a : allowed z) {t : Nat} (b : t≤20) (c : t≤15 ∨ gate z=false) :
    field t (whole z t) ∧ whole z t >>> 26=upper z t ∧
    run (station z) t=build (Watched.Control.ground t) (whole z t) := by
  induction t with
  | zero =>
    refine ⟨enters z a,?_,rfl⟩
    have h : (profile 0).1<2^26 := by decide
    rw [whole,upper,seed,Nat.shiftRight_eq_div_pow];omega
  | succ t ih =>
    obtain ⟨f,g,h⟩ := ih (by omega) (c.imp_left (fun h => by omega))
    obtain ⟨u,v,_,w⟩ := follows (by omega) f
    have no : ¬trip t (whole z t) := by
      rintro ⟨rfl,hbit⟩
      have e : gate z=false := c.resolve_left (by decide)
      rw [gate,←g,Nat.testBit_shiftRight,hbit] at e
      contradiction
    rw [if_neg no] at w
    rw [run,h,Sentry.step _ _ u,whole,upper,strip,v,g]
    exact ⟨w,rfl,rfl⟩

theorem sample {z : Nat} (a : allowed z) :
    run (station z) 15 27=gate z := by
  obtain ⟨_,g,h⟩ := stage a (t:=15) (by decide) (.inl (by decide))
  rw [h,gate,←g,Nat.testBit_shiftRight,show (27:Int)=1+↑(26:Nat) by decide,Watched.Control.right]

theorem absent {z t : Nat} (a : allowed z) (b : t<20) (c : t≤15 ∨ gate z=false) :
    ¬raw.fires (run (station z) t) := by
  obtain ⟨f,_,h⟩ := stage a (by omega) c
  rw [h,reading,(follows b f).2.2.1]
  decide

theorem hit {z : Nat} (a : allowed z) (b : gate z=true) :
    raw.fires (run (station z) 16) ∧ ∀ j<16, ¬raw.fires (run (station z) j) := by
  obtain ⟨f,g,h⟩ := stage a (t:=15) (by decide) (.inl (by decide))
  obtain ⟨u,_,_,w⟩ := follows (by decide) f
  rw [gate,←g,Nat.testBit_shiftRight] at b
  rw [if_pos (show trip 15 (whole z 15) from ⟨rfl,b⟩)] at w
  refine ⟨?_,fun j hj => absent a (by omega) (.inl (by omega))⟩
  rw [show 16=15+1 by decide,run,h,Sentry.step _ _ u,reading]
  exact w

theorem renew {z : Nat} (a : allowed z) (b : gate z=false) :
    allowed (update z) ∧ run (station z) 20=station (update z) ∧
      ∀ j<20, ¬raw.fires (run (station z) j) := by
  obtain ⟨f,g,h⟩ := stage a (t:=20) (by decide) (.inr b)
  obtain ⟨e,s⟩ := leaves f
  rw [g] at e s
  have k : Watched.Control.ground 20=Watched.Control.ground 0 :=
    (Watched.Control.period 10).trans (Watched.Control.period 0)
  exact ⟨e,by rw [h,k,s];rfl,fun _ l => absent a l (.inr b)⟩

def machine : Simulation update (fun z => gate z=true) raw where
  Rel z r := allowed z ∧ r=station z
  finish := by
    rintro z _ ⟨h,rfl⟩ g
    exact ⟨_,(hit h g).1⟩
  advance := by
    rintro z _ ⟨h,rfl⟩ g
    obtain ⟨a,b,c⟩ := renew h (Bool.eq_false_iff.mpr g)
    exact ⟨20,by decide,⟨a,b⟩,c⟩

theorem exactRaw {z : Nat} (a : allowed z) :
    raw.eventually (station z) ↔ Halts update (fun x => gate x=true) z :=
  (machine.correct (show machine.Rel z (station z) from ⟨a,rfl⟩)).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
