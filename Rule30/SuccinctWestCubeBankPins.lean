import Rule30.SuccinctWestCubeBankUse

/-! Several recurring snapshots use the very same four offsets.
All three control values are read directly, without polarity changes.
Other rays are not assumed to be fresh or independently settable. -/
namespace Rule30.Succinct.West.Wave.Cube.Four.Bank
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 8192
attribute [local irreducible] Rule30.run

def Match (u v e b : Bool) (a : Nat) :=
  a.testBit 0=b ∧ a.testBit 12=u ∧ a.testBit 20=v ∧ a.testBit 22=e

def look (d : Nat) (u v e q b : Bool) := Match u v e b (evolve (source u v e q) (77+d))

def earlyBit (u v e q : Bool) := q ^^ output 0x9f u v e
def laterBit (u v e q : Bool) := q ^^ output 0xc6 u v e

theorem pair : ∀u v e q,
    look 306 u v e q (earlyBit u v e q) ∧ look 322 u v e q (earlyBit u v e q ^^ u) := by
  unfold look Match
  decide +kernel

theorem chain : ∀u v e q,
    look 440 u v e q (laterBit u v e q) ∧
    look 490 u v e q (laterBit u v e q ^^ v) ∧
    look 734 u v e q (laterBit u v e q ^^ v ^^ (u && v)) := by
  unfold look Match
  decide +kernel

def Pins (x : Row) (k m d : Nat) (u v e b : Bool) :=
  let a := 137216*m+d
  let row := run x (date (8*k)+12+a)
  let p : Int := 5+↑a
  row p=b ∧ row (p+12)=u ∧ row (p+20)=v ∧ row (p+22)=e

variable {x : Row} {k : Nat} {u v e q : Bool}

theorem pins (h : Ready x (8*k) u v e q) (m d : Nat) (l : d≤734)
    (b : Bool) (a : look d u v e q b) : Pins x k m d u v e b := by
  have w := wide (restored h m)
  let t := 137216*m+d
  have read (i : Nat) (r : i≤22) :
      run x (date (8*k)+12+t) (5+↑t+↑i)=(evolve (source u v e q) (77+d)).testBit i := by
    rw [show date (8*k)+12+t=137216*(k+m)+(77+d) by unfold t;rw [timing];omega,run_add,
      clock _ _ _ _ w (77+d) i (by omega)]
    congr 1
    unfold t
    omega
  have z := read 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  exact ⟨z.trans a.1,(read 12 (by decide)).trans a.2.1,(read 20 (by decide)).trans a.2.2.1,
    (read 22 (by decide)).trans a.2.2.2⟩

theorem register (h : Ready x (8*k) u v e q) (m : Nat) :
    let r := earlyBit u v e q
    let s := laterBit u v e q
    Pins x k m 306 u v e r ∧ Pins x k m 322 u v e (r ^^ u) ∧
    Pins x k m 440 u v e s ∧ Pins x k m 490 u v e (s ^^ v) ∧
    Pins x k m 734 u v e (s ^^ v ^^ (u && v)) := by
  obtain ⟨a,b⟩ := pair u v e q
  obtain ⟨c,d,f⟩ := chain u v e q
  exact ⟨pins h m _ (by decide) _ a,pins h m _ (by decide) _ b,pins h m _ (by decide) _ c,
    pins h m _ (by decide) _ d,pins h m _ (by decide) _ f⟩

end Rule30.Succinct.West.Wave.Cube.Four.Bank
