import Rule30.CompassBellApertureSevenSoundPortRivetRepriseWitness

/-! An earlier delivery route on the same copy sender. Its first
signal is a literal high 11 sites west of the head, 26 ticks after
the first generated launch. Suppressing only that high will restore
the complete Reprise board at the same age. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Encore
open Reprise.Compact (root low)

open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

def patch : Nat := repriseNat% 0x28b32c262ff0cbb9097f416c8eaef9210e453e8e41c9f2d22fb4c49861414cb1a855bf61a9139bef3b45cad605c2d42c00bf2148f3c0642606fd80d039c417f3f3acd6d7a68ab5d3a97458a6ca11cc67ddf1155ce71addc8da1a376562885ed8a20ec7a564111e5247e6cd48dd92913b228712314e980a9ad138c677f135397e948ac1fcaf264741ef0c949e6630c30a8e344a018addea4dd7fc9e5f12bbf2746b825edd7e4fa40034c6a7f9aada6ae15628cd561ac8ffd8128cc8a8e0921eb1a8dd665f421588170342e879d14b2fbba9fc6bf4d7469804f9b8f9aa582dc9aa6d1115c5e889b5a739d2583f92d573b519e9c7e402a9a890e78193dc210fed180d57942e3f6ab747717e5de1f9320e0f846632cb2a300

def sky (n : Nat) : Row := fun i=>patch.testBit (i-low n).toNat
@[irreducible] def bare (n : Nat) :=
  Latch.fit (sky n) 916 (Reprise.Compact.wall n) (lay (Reprise.Compact.wall n) 8 0)

def input (n : Nat) := root n+20
def head (n : Nat) := root n+113
def gate (n : Nat) := root n+102
def child (n : Nat) := root n+882

def row (n : Nat) (b : Bool) := if b then bare n else Sentry.flip (bare n) (input n)

variable (n : Nat)

theorem surface : Top (bare n) (low n) patch := by
  intro i
  have h := (Latch.fitted (sky n) 916 (Reprise.Compact.wall n) (lay (Reprise.Compact.wall n) 8 0)).2
    0 (by decide) (low n+↑i) (by unfold Reprise.Compact.low;omega)
  rw [run,run] at h
  rw [bare,h,sky,show (low n+↑i-low n).toNat=i by omega]

theorem rear : Lower (run (bare n) 916) (Reprise.Compact.wall n) 8 := by
  intro i
  unfold bare
  have a := congrFun (Latch.fitted (sky n) 916 (Reprise.Compact.wall n) (lay (Reprise.Compact.wall n) 8 0)).1 (Reprise.Compact.wall n-↑i)
  exact a.trans ((if_pos (show Reprise.Compact.wall n-↑i≤Reprise.Compact.wall n by omega)).trans (Canal.lower (Reprise.Compact.wall n) 8 0 i))

theorem front (i : Nat) (h : i≤916) :
    Lower (run (bare n) i) 0 (8+i) := by
  have s := rear n
  rw [show 916=i+(916-i) by omega,run_add] at s
  have a := Fork.westward (Latch.west s) (i+13*(n+1))
  rw [show Reprise.Compact.wall n-41*↑(916-i:Nat)-41*↑(i+13*(n+1):Nat)=0 by
    unfold Reprise.Compact.wall Pin.base Pin.hops Pin.epoch;omega] at a
  exact a.phase (by omega)

theorem unchanged : patch >>> 2178=Reprise.Compact.patch >>> 2178 := by decide +kernel

set_option maxRecDepth 3000 in
theorem east (i : Int) (l : root n-22<i) : bare n i=Reprise.Compact.seed n i := by
  obtain ⟨a,r⟩ : ∃a : Nat,i=low n+↑(2178:Nat)+↑a :=
    ⟨(i-low n-2178).toNat,by unfold Reprise.Compact.root at l;omega⟩
  rw [r,(surface n).higher,unchanged,(Reprise.Compact.surface n).higher]

theorem right (b : Bool) (i : Int) (l : root n-22<i) :
    row n b i=Reprise.Compact.board n b i := by
  cases b
  · rw [row,if_neg (by decide),Reprise.Compact.board,if_neg (by decide),input,
      Sentry.flip,Sentry.flip,Tower.trial,Tower.trial,east _ _ l,east _ _ (by omega)]
  exact east n i l

theorem high (b : Bool) : Top (row n b) (root n) (Reprise.Compact.raw b) := by
  intro i
  rw [right _ _ _ (by omega),Reprise.Compact.exposed]

theorem finite (b : Bool) :
    Lower (row n b) (533*↑(n+1:Nat)) 8 ∧ ∀i>root n+26,row n b i=false := by
  constructor
  · have a := Latch.west (rear n)
    rw [show Reprise.Compact.wall n-41*↑(916:Nat)=533*↑(n+1:Nat) by
      unfold Reprise.Compact.wall Pin.base Pin.hops Pin.epoch;omega] at a
    intro i
    cases b
    · rw [row,if_neg (by decide),input,Sentry.flip,Tower.trial,
        if_neg (by unfold Reprise.Compact.root Reprise.Compact.low Reprise.Compact.wall Pin.base Pin.hops Pin.epoch;omega),a]
    exact a i
  intro i h
  rw [right _ _ _ (by omega)]
  exact (Reprise.Compact.finite n b).2 i h

end Encore

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
