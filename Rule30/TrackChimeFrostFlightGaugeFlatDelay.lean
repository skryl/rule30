import Rule30.TrackChimeFrostFlightGaugeFlatStation

namespace Rule30.TrackChime.Frost.Flight.Gauge.Flat
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-! Appends use only the latest station ray. Copy the delay from
its latest complete streak after counting four events per unit. -/

def Lag (x : Row) (e : Int) (d s a : Nat) :=
  Stable x e d a ∧ a+span d≤s ∧
    ∀u,Stable x e d u → u+span d≤s → u≤a

def Copy (x : Row) (e : Int) (d s k t : Nat) :=
  ∃a v,Lag x e d s a ∧ Split.Hits (Stable x e d) a (4*k) v ∧
    t=v+span d+(s-(a+span d))

def Append (x : Row) (e : Int) (s k t : Nat) :=
  if k=0 then t=s else ∃d,Last x e s d ∧ Copy x e d s k t

theorem lag (w : Word) (j s : Nat) (h : span (Ribbon.depth j)≤s) :
    ∃a,Lag (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth j) s a := by
  let H := 2*unitAt j
  let L := span (Ribbon.depth j)
  have p : H>0 := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have y (a : Nat) :
      Stable (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth j) a ↔ H∣a := by
    rw [Ribbon.depth,dates _ _ _ (by omega),Nat.pow_succ,Nat.mul_comm _ 2]
    rfl
  refine ⟨H*((s-L)/H),(y _).mpr (Nat.dvd_mul_right ..),?_,?_⟩
  · have := Nat.mul_div_le (s-L) H
    unfold L at *
    omega
  intro u z l
  obtain ⟨m,rfl⟩ := (y _).mp z
  exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le p).mpr
    (by rw [Nat.mul_comm m];unfold L;omega))

theorem bounded {w : Word} {j s a : Nat}
    (h : Lag (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth j) s a) :
    s-(a+span (Ribbon.depth j))<2*unitAt j := by
  have g := (step w j a 1 (a+2*unitAt j) h.1).mpr (by omega)
  have z : Stable (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth j) (a+2*unitAt j) := by
    cases g with
    | again p q => cases q;exact p.2.1
  have := h.2.2 _ z
  have : 0<unitAt j := Nat.two_pow_pos _
  omega

variable {w u : Word} {i n : Nat} {b : Bool}

theorem copy (w : Word) (j s k t : Nat) (h : span (Ribbon.depth j)≤s) :
    Copy (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth j) s k t ↔
      t=s+4*k*(2*unitAt j) := by
  constructor
  · rintro ⟨a,v,l,z,rfl⟩
    rw [(step _ _ _ _ _ l.1).mp z]
    have := l.2.1
    omega
  intro y
  obtain ⟨a,l⟩ := lag w j s h
  have := l.2.1
  exact ⟨a,_,l,(step _ _ _ _ _ l.1).mpr rfl,by omega⟩

theorem append (g : Online.At w i (b::u) n) (k t : Nat) :
    Append (Ribbon.row w) (Ribbon.edge w) (Arm w i n) k t ↔
      t=Arm w i n+k*Online.period i (b::u) := by
  have h := Nat.le_trans (Nat.le_of_lt (beforeNext (i+u.length)))
    (Nat.le_of_lt (horizon g).1)
  by_cases z : k=0
  · simp [Append,z]
  simp only [Append,if_neg z,last g,exists_eq_left,copy _ _ _ _ _ h]
  rw [←Point.range,List.length_cons,←Nat.add_assoc,stretched,
    Nat.mul_comm 4 k,Nat.mul_assoc k]
  rw [←Nat.mul_assoc 4 2]

end Rule30.TrackChime.Frost.Flight.Gauge.Flat
