import Rule30.BobbinLogicDepthCarryPass

/-! Follow the first answer east. The subsequent crossing observes the reset without measuring distance or reading a rank. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

/-- East-moving continuation of the actual write at J−1. -/
def line (s t r : Nat) : Int :=
  Launch.target s t - 1 + (↑r - ↑(s+t+1 : Nat))

def shift (s t : Nat) : Int := if Launch.tap s t (-25) then 2 else 1

theorem track {s t : Nat} (a : Event s t) (r : Nat) :
    line s t r = ↑r + atDepth (Launch.distance s t+2) := by
  have h := (Launch.nearest a).1
  unfold line Launch.target Launch.pick
  unfold Launch.distance at h ⊢
  cases e : Launch.tap s t (-25) <;> simp [e,atDepth] at * <;> omega

/-- The western cell of a later pair crosses the selected offset
from the answer exactly once. -/
theorem meet (s t q v : Nat) :
    (↑q-26-↑v : Int) = line s t (q+v)+shift s t ↔ v=t := by
  unfold line Launch.target Launch.pick shift
  cases Launch.tap s t (-25) <;> simp <;> omega

def Signal (s t r : Nat) :=
  ∃q v : Nat, 0<q ∧ Light q ∧ r=q+v ∧ s+t<r ∧
    (↑q-26-↑v : Int)=line s t r+shift s t ∧
    (∀i : Nat,i<v → Launch.high q i=true) ∧
    (if Launch.tap s t (-25) then Launch.high q v else Launch.tap q v (-25))=true

theorem localIff (s t r : Nat) :
    Signal s t r ↔ ∃q : Nat,Cross s t q ∧ r=q+t := by
  constructor
  · rintro ⟨q,v,_,h,rfl,l,c,a,b⟩
    have := (meet _ _ _ _).mp c
    subst v
    exact ⟨q,⟨by omega,h,a,b⟩,rfl⟩
  rintro ⟨q,⟨l,h,a,b⟩,rfl⟩
  exact ⟨q,t,by omega,h,rfl,by omega,(meet s t q t).mpr rfl,a,b⟩

def Contact (s t r : Nat) :=
  Signal s t r ∧ ∀i : Nat,i<r → ¬Signal s t i

theorem alarm (k n r : Nat) :
    Contact (beginAt k n) (Launch.duration k) r ↔ r=resetTick k n+Launch.duration k := by
  let s := beginAt k n
  let t := Launch.duration k
  have e := (noticeIff k n (resetTick k n)).mpr rfl
  have b : Signal s t (resetTick k n+t) := (localIff _ _ _).mpr ⟨_,e.1,rfl⟩
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨q,g,rfl⟩ := (localIff _ _ _).mp h
    have m := e.2 q g
    by_cases l : resetTick k n < q
    · exact False.elim (a _ (Nat.add_lt_add_right l _) b)
    omega
  intro h
  subst r
  refine ⟨b,?_⟩
  intro i l f
  obtain ⟨q,g,rfl⟩ := (localIff _ _ _).mp f
  have m := e.2 q g
  omega

theorem minimum (k : Nat) : 7 ≤ depth false false k := by
  have g := (Trace.rank false false k).2.2
  let d := depth false false k
  have h : 0 < d := g.pos
  by_cases v : 7 ≤ d
  · exact v
  have r := Use.installed Use.original (2^k)
  have j {z : Row} {m u x y : Bool} (e : Use.Entry z m u x y) : z (atDepth d)=false := by
    have b := (Use.layout m u x y).2.2.2.2.1 ⟨6-d,by omega⟩
    dsimp only at b
    rw [← e,show -36+↑(6-d+4:Nat)=atDepth d by unfold atDepth;omega] at b
    exact b
  exact False.elim (Bool.noConfusion (g.change.symm.trans (j r)))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
