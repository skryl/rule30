import Rule30.TrackChimeFrostFlightGaugeFlatRead

namespace Rule30.TrackChime.Frost.Flight.Gauge.Flat
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-! A sequence of discoveries needs only the latest depth.
At each activation the next depth can also be recovered by
comparing the prefix now and after eight local returns. -/

inductive Station (x : Row) (e : Int) : Nat → Nat → Nat → Prop
  | first {d} : Nearest x e 2 d → Station x e 0 2 d
  | more {i a d t h} : Station x e i a d →
      Split.Hits (Stable x e d) a 7 t → Nearest x e t h → Station x e (i+1) t h

theorem step (w : Word) (i s k t : Nat)
    (a : Stable (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i) s) :
    Split.Hits (Stable (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i)) s k t ↔
      t=s+k*(2*unitAt i) := by
  rw [Ribbon.depth,returns _ _ _ _ _ (by omega) a,Nat.pow_succ,unitAt,Nat.mul_comm _ 2]

theorem station (w : Word) (i t d : Nat) :
    Station (Ribbon.row w) (Ribbon.edge w) i t d ↔
      t=2*unitAt i ∧ d=Ribbon.depth i := by
  have next (i y : Nat) :
      Split.Hits (Stable (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i)) (2*unitAt i) 7 y ↔
        y=2*unitAt (i+1) := by
    rw [step,stretched]
    · omega
    rw [Ribbon.depth,dates _ _ _ (by omega),Nat.pow_succ,unitAt,Nat.mul_comm _ 2]
    exact Nat.dvd_refl _
  have find (i d : Nat) :
      Nearest (Ribbon.row w) (Ribbon.edge w) (2*unitAt i) d ↔ d=Ribbon.depth i := by
    rw [unitAt,Nat.mul_comm 2,←Nat.pow_succ,nearest,Ribbon.depth]
  constructor
  · intro f
    induction f with
    | first h => exact ⟨rfl,(find 0 _).mp h⟩
    | @more i a d t h _ b c ih =>
      obtain ⟨rfl,rfl⟩ := ih
      rw [(next ..).mp b] at c
      exact ⟨(next ..).mp b,(find ..).mp c⟩
  rintro ⟨rfl,rfl⟩
  induction i with
  | zero => exact .first ((find ..).mpr rfl)
  | succ i ih => exact .more ih ((next ..).mpr rfl) ((find ..).mpr rfl)

def Last (x : Row) (e : Int) (s d : Nat) :=
  ∃i a,Station x e i a d ∧ a≤s ∧ ∀k t c,Station x e k t c → t≤s → t≤a

theorem last {w u : Word} {i n : Nat} {b : Bool} (g : Online.At w i (b::u) n) (d : Nat) :
    Last (Ribbon.row w) (Ribbon.edge w) (Arm w i n) d ↔ d=Ribbon.depth (i+u.length) := by
  have eq : Last (Ribbon.row w) (Ribbon.edge w) (Arm w i n) d ↔
      ∃q,Recent (Ribbon.row w) (Ribbon.edge w) (Arm w i n) (d::q) := by
    constructor
    · rintro ⟨j,a,c,y,z⟩
      exact ⟨_,j,a,d,_,rfl,(schedule ..).mpr ⟨((station ..).mp c).1,((station ..).mp c).2,rfl⟩,
        y,fun k t h p v l => z k t h ((station ..).mpr
          ⟨((schedule ..).mp v).1,((schedule ..).mp v).2.1⟩) l⟩
    rintro ⟨q,j,a,h,p,e,c,y,z⟩
    rw [List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨j,a,(station ..).mpr ⟨((schedule ..).mp c).1,((schedule ..).mp c).2.1⟩,
      y,fun k t v z' l => z k t v _ ((schedule ..).mpr
        ⟨((station ..).mp z').1,((station ..).mp z').2,rfl⟩) l⟩
  rw [eq]
  simp only [recent g,taps,List.cons.injEq,Ribbon.depth,exists_and_right,exists_eq',and_true]
  simp

def Difference (x : Row) (e : Int) (a t d : Nat) :=
  0<d ∧ cell x e t d≠cell x e a d ∧ ∀j,0<j → j<d → cell x e t j=cell x e a j

theorem difference (w : Word) (r s d : Nat) :
    Difference (Ribbon.row w) (Ribbon.edge w) s (s+2^r) d ↔ d=singleton.distance r := by
  have a : Difference (Ribbon.row w) (Ribbon.edge w) s (s+2^r) (singleton.distance r) := by
    refine ⟨positive _,?_,?_⟩
    · have h := Gauge.stride w s r 1
      rw [Nat.mul_one,decide_eq_true (by decide),Bool.xor_true] at h
      rw [h];simp
    intro p y l
    have g := singleton.periodic s r 1 (15-↑p) (by
      change (15:Int)-↑(singleton.distance r)<15-↑p;omega)
    rw [Clock.row,Clock.row,show singleton.P=1 from rfl,Nat.one_mul,Nat.one_mul,Nat.mul_one] at g
    rw [Ribbon.raw _ _ _ y,Ribbon.raw _ _ _ y]
    exact g
  constructor
  · rintro ⟨p,y,l⟩
    by_cases h : d<singleton.distance r
    · exact (y (a.2.2 _ p h)).elim
    by_cases k : d>singleton.distance r
    · exact (a.2.1 (l _ a.1 k)).elim
    omega
  rintro rfl;exact a

theorem move (w : Word) (i s c : Nat)
    (a : Stable (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i) s) :
    (∃t,Split.Hits (Stable (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i)) s 8 t ∧
      Difference (Ribbon.row w) (Ribbon.edge w) s t c) ↔ c=Ribbon.depth (i+1) := by
  have v : 8*(2*unitAt i)=2^(3*(i+1)+1) := by
    rw [Nat.pow_succ,←unitAt,stretched];omega
  simp only [step _ _ _ _ _ a,v,exists_eq_left,difference]
  rfl

end Rule30.TrackChime.Frost.Flight.Gauge.Flat
