import Rule30.CouplerEchoTrack

/-! The one-tick setup and odd stride only translate the address.
The first three program cells are the raw Binary table 100. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal (Lower lay lower upper trace Off Locked)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Equal (pin roof position topPosition strict west)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Contact (Onset)

variable (q : Loop.Setup) (a b : Bool)

theorem top : start q a b (roof q)=true := by
  have m (t : Nat) : run (start q a b) t (roof q+↑t)=start q a b (roof q) := by
    have f := (unit q a b).fixed t (roof q) (Int.le_refl _)
    rw [Clock.row,show (unit q a b).P=1 from rfl,Nat.one_mul] at f
    exact f
  have e := m (entry q)
  have l : ref.tap (rank q.k)<0 := by
    rw [place];have := strict q;rw [summit] at this;omega
  rw [show roof q+↑(entry q)=0 by rw [summit];omega,exposed _ _ _ _ l] at e
  exact e.symm.trans (by decide)

def launch := run (start q a b) 1

theorem crown : launch q a b (roof q+1)=true := by
  rw [launch,run,step,run,Int.add_sub_cancel,top,support q a b _ (by omega),
    support q a b _ (by omega)];rfl

theorem east (i : Int) (h : roof q+1<i) : launch q a b i=false := by
  rw [launch,run,step,run,support q a b _ (by omega),support q a b _ (by omega),
    support q a b _ (by omega)];rfl

variable {p : Nat} (g : p%2=1)

include g in
theorem shifted (j : Nat) :
    Rightmost (frame (launch q a b) (p*2^j)) (launch q a b) ((unit q a b).tap j+1) := by
  let c := unit q a b
  have h : Rightmost (c.row (0+2^j*p)) (c.row 0) (c.tap j) := by
    constructor
    · rw [c.stride,g,decide_eq_true (show 1=1 by rfl),Bool.xor_true]
      simp
    exact c.periodic 0 j p
  rw [c.zero,Nat.zero_add,Nat.mul_comm (2^j),Clock.row,show c.P=1 from rfl,Nat.one_mul] at h
  have e := h.after 1
  rw [commute,Int.natCast_one] at e
  exact e

def clock (e : Nat) : Clock where
  x := launch q a b
  d := roof q+1
  P := p
  E := e
  B j := (unit q a b).distance j
  H i l := by
    have h (u : Int) (v : roof q≤u) : frame (start q a b) p u=start q a b u := by
      have z := (unit q a b).fixed p u v
      rw [Clock.row,show (unit q a b).P=1 from rfl,Nat.one_mul] at z
      exact z
    rw [launch,←commute]
    exact light_cone fun j r _ => h j (by omega)
  L j := by
    have v := (shifted q a b g j).1
    rw [Clock.tap,show (unit q a b).d=roof q from rfl,
      show roof q-↑((unit q a b).distance j)+1=roof q+1-↑((unit q a b).distance j) by omega] at v
    exact v

theorem tap (e : Nat) (j : Nat) :
    (clock q a b g e).tap j=(unit q a b).tap j+1 :=
  ((clock q a b g e).change j).unique (shifted q a b g j)

end Rule30.Coupler.Echo
