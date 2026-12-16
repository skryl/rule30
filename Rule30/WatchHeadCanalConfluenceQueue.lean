import Rule30.WatchHeadCanalConfluenceBoard

/-! Only ten sites below the data rays have changed.
The fixed Dyad command table and both later taps are unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
open Flare.Retry
open Fast (Clock Top)

namespace Trial
variable (r : Trial)

theorem header : Top (board r.a r.b) 99 6 := by
  have h := r.upper.higher 57
  rw [show (Dyad.fuel r.a r.b)>>>57=6 from (Dyad.short r.a r.b).high] at h
  exact h

def clock : Clock where
  x := board r.a r.b
  d := (99:Int)
  P := 2
  E := Binary.age 0 (Dyad.tape [r.a,r.b])
  H := by
    simpa only [Int.natCast_zero,Int.add_zero] using
      (header r).returns (k:=0) (P:=2) (by decide +kernel)
  B j := ((99:Int)-Anchor.inspect (2^(1+j))).toNat
  L j := by
    have s := Anchor.deep (2^(1+j))
    have b : 0≤(↑(2^(1+j):Nat):Int) := Int.ofNat_nonneg _
    rw [show 2*2^j=2^(1+j) by rw [Nat.pow_add],
      show (99:Int)-↑((99:Int)-Anchor.inspect (2^(1+j))).toNat=
        Anchor.inspect (2^(1+j)) by omega]
    exact Anchor.changed r.prepared _

theorem loaded : Binary.Loaded (clock r) Dyad.program := by
  have h : (List.ofFn fun i : Fin (Fast.raw Dyad.program).length =>
      (6:Nat).testBit i.val)=Fast.raw Dyad.program := by decide +kernel
  apply Eq.trans _ h
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact header r i.val

theorem command (k : Nat) :
    let c := clock r
    let i := Binary.elapsed Dyad.program (Dyad.tape [r.a,r.b]) k
    let j := Binary.elapsed Dyad.program (Dyad.tape [r.a,r.b]) (k+1)
    let s := Dyad.current [r.a,r.b] k
    Binary.State c s i ∧ Binary.parse c 4 (c.row i) k s.tape=true ∧
    i<j ∧ (∀d,Binary.Move c [2,2] (c.row i) d ↔ i+d=j) ∧
    Binary.State c (Dyad.current [r.a,r.b] (k+1)) j := by
  obtain ⟨p,q,t,u,v,h,z⟩ := Binary.move (loaded r) rfl (Dyad.active (w:=[r.a,r.b]) (by simp) (k+1))
  dsimp only
  unfold Dyad.current
  rw [Flare.Focus.Path.successor,←h]
  refine ⟨p,q,by omega,?_,z⟩
  intro d
  exact (v d).trans Nat.add_left_cancel_iff.symm


theorem positions :
    r.clock.tap 5=42+↑(Dyad.slotA r.a r.b) ∧ r.clock.tap 7=42+↑(Dyad.slotB r.a r.b) := by
  constructor
  · apply r.clock.locate (r.upper.higher _) 5
    rcases r with ⟨a,b,u,v,w⟩
    dsimp only [clock]
    cases a <;> cases b <;> decide +kernel
  apply r.clock.locate (r.upper.higher _) 7
  rcases r with ⟨a,b,u,v,w⟩
  dsimp only [clock]
  cases a <;> cases b <;> decide +kernel

theorem input : board r.a r.b 95=r.a ∧ board r.a r.b 92=r.b := by
  obtain ⟨h,g⟩ := Dyad.input r.a r.b
  exact ⟨h,g⟩

theorem rays :
    ↑r.first=r.clock.tap 5+↑r.e ∧ ↑r.right=r.clock.tap 5+↑r.f ∧
    ↑r.left=r.clock.tap 7+↑r.f := by
  obtain ⟨p,q⟩ := r.positions
  unfold first right left
  rw [p,q]
  omega

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
