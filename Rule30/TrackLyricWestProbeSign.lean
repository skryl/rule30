import Rule30.TrackLyricWestProbeExpiry

/-! When the countdown expires, report exactly if the depth word
starts with a nonempty run of ones followed by 001. The alert
itself depends only on the present depth and expiration. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1600

def spotted (p : CTS.Program) (f : Nat → Pair) (t : Nat) :=
  ∃N z,found p f N ∧ beginTime p N≤t ∧ station p f N t=some (0,z) ∧ mark z
def reports (p : CTS.Program) (x : Row) := ∃t,spotted p (signal x) t

variable {p : CTS.Program} {P v w : Word} {t k : Nat} {z : List Pair}

theorem present (o : opening p w k t) (g : arrives p w k t)
    (e : station p (trace p w) w.length (date p w k t)=some (0,z)) :
    mark z ↔ line p w k=[] := by
  obtain ⟨a,l,_,s,y,q⟩ := g
  rw [e] at q
  have u := congrArg Prod.snd (Option.some.inj q)
  dsimp only at u
  rw [u]
  exact status o a l y (Nat.add_sub_of_le (Nat.le_of_lt (pos y))).symm

theorem onTime (o : opening p w k t) (g : arrives p w k t) :
    spotted p (trace p w) (date p w k t) ↔ line p w k=[] := by
  constructor
  · rintro ⟨N,v,y,_,e,q⟩
    obtain rfl := (learned ..).mp y
    exact (present o g e).mp q
  intro h
  obtain ⟨_,_,e⟩ := g.2.2.2
  exact ⟨_,_,(learned ..).mpr rfl,g.2.2.1,e,(present o g e).mpr h⟩

theorem equivalent (P v : Word) (t : Nat) :
    spotted (table P) (trace (table P) (true::v)) t ↔
      event (table P) (trace (table P) (true::v)) t := by
  constructor
  · rintro ⟨N,z,a,b,e,h⟩
    obtain rfl := (learned ..).mp a
    obtain ⟨k,u,y,o,c⟩ := visited b e
    rw [←c] at e ⊢
    exact terminal o ((present o (every o y) e).mp h)
  intro f
  obtain ⟨k,u,o,g,c,_⟩ := actual f
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) g
  rw [c]
  exact (onTime o (every o i)).mpr g

theorem signals (P w : Word) (a : ∃v,w=true::v) :
    let p := table P
    reports p ((Queue.code p).row w) ↔ accepts p ((Queue.code p).row w) := by
  obtain ⟨v,rfl⟩ := a
  exact exists_congr (equivalent P v)

theorem fixedSign (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    reports Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (signals Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans (fixed p s)

theorem twinSign (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    reports Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (signals Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans (twin p s)

end Rule30.TrackLyric.West.Probe.Stretch
