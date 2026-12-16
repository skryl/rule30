import Rule30.QueueDialSoloSelect

/-! The 75-cell patch itself carries the nine-slot source table.
All three voting sites are genuine taps on this clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
open Vote (Bits)
open Ruler (frame)
open Tower.Sentry.Canal (Lower witness)
open Flare.Focus.Path (live)

variable (v : Bits)

theorem header : Fast.Top (row v) 65 0x6be := by
  have h := (installed v).higher 64
  rw [(width v).2.2] at h
  exact h

theorem west : Lower (row v) 0 0 := Tower.Sentry.Canal.lower _ _ _

def base (v : Bits) : Fast.Clock where
  x := row v
  d := 65
  P := 16
  E := 0
  B j := witness 0 65 (2^(4+j))
  H i h := (header v).returns (k:=0) (P:=16) (by decide) i (by omega)
  L j := by
    have q := (west v).changed 65 (4+j)
    rw [Nat.pow_add] at q ⊢
    exact q

def clock (v : Bits) := Shift.clock (base v) 0 0 7 (by decide) (Binary.age 0 (Tri.tape v))

theorem fixed : (clock v).x=row v ∧ (clock v).P=112 := by
  simp only [clock,Shift.clock,base,Nat.mul_zero,run,Shift.scale,Nat.pow_zero,Nat.one_mul]
  exact ⟨True.intro,True.intro⟩

theorem loaded : Binary.Loaded (clock v) Tri.machine := by
  apply Shift.loaded
  have h : (List.ofFn fun i : Fin (Fast.raw Tri.machine).length =>
      (0x6be:Nat).testBit i.val)=Fast.raw Tri.machine := by decide +kernel
  apply Eq.trans _ h
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact header v i.val

private theorem moved (i : Int) (h : 5≤i) :
    row v i=frame Common.core.x (phase v) (Tall.base+(i-5)) := by
  have p := rebase v 0 i h
  rwa [Ruler.origin,Nat.add_zero] at p

private theorem locate (j : Nat) (a : Int) (l : 5≤a)
    (u : Common.core.tap j=Tall.base+(a-5)) : (clock v).tap j=a := by
  have q := Ruler.front (Common.core.change j) (phase v)
  rw [Fast.Clock.row,←Ruler.add,Common.period,Nat.add_comm,u] at q
  apply ((clock v).change j).unique
  rw [Fast.Clock.row,(fixed v).1,(fixed v).2]
  constructor
  · rw [rebase _ _ _ l,moved _ _ l]
    exact q.1
  intro i h
  rw [rebase _ _ _ (by omega),moved _ _ (by omega)]
  exact q.2 _ (by omega)

theorem taps : (clock v).tap 9=35 ∧ (clock v).tap 14=24 ∧ (clock v).tap 17=18 := by
  have h := Common.taps
  exact ⟨locate v _ _ (by decide) (by unfold Tall.base;omega),
    locate v _ _ (by decide) (by unfold Tall.base;omega),
    locate v _ _ (by decide) (by unfold Tall.base;omega)⟩

theorem advance (i : Nat) (a : live Tri.machine (Tri.tape v) (i+1)) :
    let c := clock v
    let n := Binary.elapsed Tri.machine (Tri.tape v) i
    let s := Tri.state v i
    Binary.State c s n ∧ Binary.parse c 13 (c.row n) i s.tape=true ∧
    ∃ k,0<k ∧ (∀z,Binary.Move c Tri.shape (c.row n) z ↔ z=k) ∧
      n+k=Binary.elapsed Tri.machine (Tri.tape v) (i+1) ∧
      Binary.State c (CTS.next s) (n+k) :=
  Binary.move (loaded v) rfl a

theorem launch :
    let c := clock v
    let n := Binary.elapsed Tri.machine (Tri.tape v) 8
    let y := c.row n
    Binary.State c (Tri.state v 8) n ∧ Binary.parse c 13 y 8 (Tri.output v)=true ∧
    c.P*n=date v ∧ strobe y=true ∧ Tri.votes c y=(v.c,!v.b,!v.a) ∧
    (alarm y=true ↔ Halts CTS.next CTS.halted (Tri.start v)) := by
  have q := advance v 8 (Tri.here v)
  dsimp only at q ⊢
  rw [Tri.whenRead,(Tri.generated v).2.2] at q
  rw [Tri.whenRead]
  refine ⟨q.1,q.2.1,by rw [(fixed v).2];rfl,?_⟩
  rw [Fast.Clock.row,(fixed v).1,(fixed v).2,←date]
  have h := (first v).1
  have r := selected v (date v) h
  have a := congrArg Bits.a r
  have b := congrArg Bits.b r
  have c := congrArg Bits.c r
  simp only [read] at a b c
  refine ⟨h,?_,?_⟩
  · rw [Tri.votes,(taps v).1,(taps v).2.1,(taps v).2.2,c,←a,←b,
      Bool.not_not,Bool.not_not]
  rw [alarm,h,r,Bool.true_and,Tri.verdict]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
