import Rule30.CompassDuoEvent

/-!
An instantaneous halt test for all ordinary times on the original
Queue installation. The three external positions and their remote
origin flags remain resources of the observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (Tracks State Command)
open Queue (budget data code)
open Pulse (Word)
open CTS (Config Program next halted)
open ForwardRhythm (Read width)
open ForwardSlice (Device device)
open ForwardTandem (loaded)
open ForwardLocal (serial table)

inductive Reports (d : Nat) (D : Device) : Bool → State → Prop
  | hear {m s} : Event d m s → Reports d D m s
  | follow {m s t e} : Read d s.pair s.clock e → Command d D s t →
      Connect d m s t e → Reports d D (atEnd e) t → Reports d D m s

def alarm (size d : Nat) (x : Row) :=
  Reports d (serial size d x) true (Axle.first d x)

def prelude (k : Nat) : Bank :=
  if k=0 then ⟨1,0,1⟩ else shift ⟨0,0,0⟩ ⟨8,0,24⟩ k

theorem armed (d : Nat) :
    prelude (budget d 1)=entry true (width d 0) ∧
    (∀ k pair, ¬flash d (prelude k) pair) ∧
    ∀ k, ∃ v, speed d v ∧ shift (prelude k) v 1=prelude (k+1) := by
  obtain ⟨i,g,h⟩ := header d
  refine ⟨by rw [prelude,if_neg (Nat.ne_of_gt (Axle.positive _)),g],?_,?_⟩
  · rintro (_|k) pair
    · apply dark
      simp [prelude,safe,away]
    rw [prelude,if_neg (by omega)]
    exact fun f => h _ (by omega) f.1
  rintro (_|k)
  · exact ⟨⟨7,0,23⟩,by apply normal <;> decide,rfl⟩
  exact ⟨_,i,by simp [prelude,shift];omega⟩

variable {p : Program} {O : Nat} {c : Config p} {m : Bool} {s : State}

theorem empty (h : Tracks O s c) (f : halted c) (m : Bool) :
    Reports (data p).length (device p) m s := by
  have q := h
  obtain ⟨_,_,_,_,_,a⟩ := q
  rw [f] at a
  obtain ⟨e,v,b,_,_,z⟩ := a.drain
  let d := (data p).length
  let y : State := ⟨e.out d,e.clock,(s.slot+1)%p.size⟩
  have w : Command d (device p) s y := by
    refine ⟨e,false,v,b,?_,rfl⟩
    obtain ⟨j,_,_,l,_⟩ := h
    rw [j,l,ForwardTandem.instruction]
    exact .idle
  obtain ⟨_,j,_⟩ := z.stop
  exact .follow v w (connect h v w m) (.hear ((event (s:=y) j z.clock).mpr (terminal z j)))

theorem sound (h : Tracks O s c) (g : Reports (data p).length (device p) m s) :
    Halts next halted c := by
  induction g generalizing c with
  | hear i =>
    by_cases f : halted c
    · exact ⟨0,f⟩
    exact False.elim (silent h f _ i)
  | follow _ u _ _ ih =>
    by_cases f : halted c
    · exact ⟨0,f⟩
    obtain ⟨n,r⟩ := ih (Axle.Tracks.advance h f u)
    exact ⟨n+1,r⟩

theorem complete (h : Tracks O s c) (g : Halts next halted c) (m : Bool) :
    Reports (data p).length (device p) m s := by
  obtain ⟨n,r⟩ := g
  induction n generalizing s c m with
  | zero => exact empty h r m
  | succ n ih =>
    by_cases f : halted c
    · exact empty h f m
    obtain ⟨_,i,_⟩ := Axle.Tracks.read h
    obtain ⟨_,u,k⟩ := Axle.Tracks.step h f
    exact .follow i u (connect h i u m) (ih k _ r)

theorem correct (p : Program) (w : Word) :
    Halts next halted (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) := by
  rw [alarm,table,loaded]
  exact ⟨fun g => complete (Axle.tracks p w) g _,sound (Axle.tracks p w)⟩

end Rule30.Rotor.Front.Pair.Compass.Duo
