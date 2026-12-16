import Rule30.DoubleRelayBobbinTrackQuietRelayIntervene

/-! Source interface. One warmup tick gives an even absolute opening
at every Quiet rank. One optional change in the initial aperture
chooses the polarity without touching the earlier command rays. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false

def gap (k : Nat) := (-1-clock.tap (k+1)).toNat
def warm (w : Word) := clock.row (age 0 w-1)

theorem width (k : Nat) (l : 1≤k) : 4≤gap k := by
  have := margin k
  unfold gap
  omega

theorem length (k : Nat) : clock.tap (k+1)+↑(gap k)= -1 := by
  have := margin k
  unfold gap
  omega

theorem warmed (w : Word) (j : Int) : run (warm w) 1 (j+1)=board w j := by
  have p : age 0 w-1+1=age 0 w := by unfold age;simp;omega
  have g := congrFun (clock.add (age 0 w-1) 1) j
  rw [p,show clock.P=1 from rfl,Nat.one_mul] at g
  exact g.symm

def calibrate (d : Nat) (p : Bool) := accept d (!p)

theorem corrected (d : Nat) (p b : Bool) :
    accept d (b ^^ calibrate d p)=(b == p) := by
  unfold calibrate accept
  split <;> cases p <;> cases b <;> decide

variable (p : CTS.Program) (w : Word) (r : Nat → Nat) (k n : Nat)

def half := (Relay.date p w r k+1)/2

theorem clocked : 2*half p w r k=Relay.date p w r k+1 := by
  have d : 2∣age 0 w+Relay.date p w r k :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤k+1 by omega)) (opening p w r k)
  unfold half
  unfold age at d
  simp only [Nat.pow_zero,Nat.one_mul] at d
  omega

def shift := origin (gap k) n (half p w r k)-clock.tap (k+1)
def raw : Row := fun j => warm w (j-shift p w r k n)

theorem translated (s : Nat) (j : Int) :
    run (raw p w r k n) (s+1) (j+shift p w r k n+1)=run (board w) s j := by
  induction s generalizing j with
  | zero =>
    rw [run,run,Rule30.step,run,raw,raw,raw]
    have e := warmed w j
    rw [run,Rule30.step,run] at e
    rwa [show j+shift p w r k n+1-1-shift p w r k n=j+1-1 by omega,
      show j+shift p w r k n+1-shift p w r k n=j+1 by omega,
      show j+shift p w r k n+1+1-shift p w r k n=j+1+1 by omega]
  | succ s ih =>
    rw [run]
    conv => rhs;rw [run]
    rw [Rule30.step,Rule30.step,
      show j+shift p w r k n+1-1=j-1+shift p w r k n+1 by omega,
      show j+shift p w r k n+1+1=j+1+shift p w r k n+1 by omega,ih,ih,ih]

theorem align (s : Nat) : position k s+shift p w r k n+1=
    origin (gap k) n (half p w r k)+↑(s+1:Nat) := by unfold shift position;omega

theorem live :
    run (raw p w r k n) (2*half p w r k) (site (gap k) n (half p w r k))=
      (line p w k).headD false := by
  have e := translated p w r k n (Relay.date p w r k) (position k (Relay.date p w r k))
  rw [align,←clocked,origin,Int.sub_add_cancel] at e
  exact e.trans (retry_bits p w r k)

theorem above (j : Int) (l : 0<j) :
    run (raw p w r k n) (2*half p w r k) (site (gap k) n (half p w r k)+j)=
      TrackBeacon.pair (clock.tap (k+1)+j) := by
  have e := translated p w r k n (Relay.date p w r k)
    (clock.tap (k+1)+j+↑(Relay.date p w r k))
  have a := align p w r k n (Relay.date p w r k)
  rw [←clocked,origin,Int.sub_add_cancel] at a
  unfold position at a
  rw [←clocked,show clock.tap (k+1)+j+↑(Relay.date p w r k)+shift p w r k n+1=
    site (gap k) n (half p w r k)+j by omega] at e
  exact e.trans (Quiet.east (opening p w r k) _ (by omega))

variable (pol : Bool)

def source := if calibrate (gap k) pol then
    Beam.veto (raw p w r k n) 0 (origin (gap k) n (half p w r k)) else raw p w r k n

theorem version (s : Nat) :
    let j := origin (gap k) n (half p w r k)+↑s
    run (source p w r k n pol) s j=
      (run (raw p w r k n) s j ^^ calibrate (gap k) pol) ∧
    ∀q>j,run (source p w r k n pol) s q=run (raw p w r k n) s q := by
  intro j
  rw [source]
  cases e : calibrate (gap k) pol
  · simp
  have f := (Port.edge (raw p w r k n) 0 (origin (gap k) n (half p w r k))).after s
  rw [run] at f
  rw [if_pos rfl,Bool.xor_true]
  exact ⟨(show ∀u v : Bool,u≠v → u= !v by decide) _ _ f.1,f.2⟩

theorem pair (l : 1≤k) :
    Pair (run (source p w r k n pol) (2*half p w r k))
      (site (gap k) n (half p w r k)) (gap k)
      ((line p w k).headD false ^^ calibrate (gap k) pol) := by
  have t := width k l
  have z := length k
  have q := version p w r k n pol (2*half p w r k)
  dsimp only [origin] at q
  rw [Int.sub_add_cancel] at q
  refine ⟨t,?_,?_,?_,?_⟩
  · rw [q.1,live]
  · intro j a u
    let c := site (gap k) n (half p w r k)
    rw [q.2 _ a,show j=c+(j-c) by omega,above _ _ _ _ _ _ (by unfold c;omega),
      TrackBeacon.pair,decide_eq_false (by unfold c;omega)]
  · rw [q.2 _ (by omega),above _ _ _ _ _ _ (by omega),z]
    decide
  rw [q.2 _ (by omega),Int.add_assoc,above _ _ _ _ _ _ (by omega),←Int.add_assoc,z]
  decide

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
