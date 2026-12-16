import Rule30.QueueDialDockSignal

/-! The stationary entrance on the west does not change the program,
the live parser or the tap positions on the east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
open Vote (Bits)
open Tower.Sentry.Canal (Lower witness)
open Flare.Focus.Path (live)
open Ruler (frame)

variable (v : Bits)

theorem header : Fast.Top (initial v) (shift v+65) 0x6be := by
  have h := (seed v).higher 64
  rw [(Solo.width v).2.2,show shift v+1+↑(64:Nat)=shift v+65 by omega] at h
  exact h

def base (v : Bits) : Fast.Clock where
  x := initial v
  d := shift v+65
  P := 16
  E := 0
  B j := witness 0 (shift v+65) (2^(4+j))
  H i h := (header v).returns (k:=0) (P:=16) (by decide) i (by omega)
  L j := by
    have q := (west v).changed (shift v+65) (4+j)
    rw [Nat.pow_add] at q ⊢
    exact q

def clock (v : Bits) := Shift.clock (base v) 0 0 7 (by decide) (Binary.age 0 (Tri.tape v))

theorem fixed : (clock v).x=initial v ∧ (clock v).P=112 := by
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

private theorem locate (j : Nat) (l : 1≤(Solo.clock v).tap j) :
    (clock v).tap j=shift v+(Solo.clock v).tap j := by
  have q := (Solo.clock v).change j
  rw [Fast.Clock.row,(Solo.fixed v).1,(Solo.fixed v).2] at q
  have a (t : Nat) (i : Int) (h : 1≤i) :
      frame (initial v) t (shift v+i)=frame (Solo.row v) t i := preserved v t i h
  have b (i : Int) (h : 1≤i) : initial v (shift v+i)=Solo.row v i := by
    have e := a 0 i h
    rwa [Ruler.origin,Ruler.origin] at e
  apply ((clock v).change j).unique
  rw [Fast.Clock.row,(fixed v).1,(fixed v).2]
  constructor
  · rw [a _ _ l,b _ l]
    exact q.1
  intro i h
  obtain ⟨k,rfl⟩ : ∃k:Int,i=shift v+k := ⟨i-shift v,by omega⟩
  rw [a _ _ (by omega),b _ (by omega)]
  exact q.2 _ (by omega)

theorem taps :
    (clock v).tap 9=shift v+35 ∧ (clock v).tap 10=shift v+34 ∧
    (clock v).tap 14=shift v+24 ∧ (clock v).tap 17=shift v+18 := by
  obtain ⟨a,b,c⟩ := Solo.taps v
  have e := Branch.tap10 v
  rw [locate v 9 (by omega),locate v 10 (by omega),
    locate v 14 (by omega),locate v 17 (by omega),a,b,c,e]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem advance (i : Nat) (a : live Tri.machine (Tri.tape v) (i+1)) :
    let c := clock v
    let n := Binary.elapsed Tri.machine (Tri.tape v) i
    let s := Tri.state v i
    Binary.State c s n ∧ Binary.parse c 13 (c.row n) i s.tape=true ∧
    ∃ k,0<k ∧ (∀z,Binary.Move c Tri.shape (c.row n) z ↔ z=k) ∧
      n+k=Binary.elapsed Tri.machine (Tri.tape v) (i+1) ∧
      Binary.State c (CTS.next s) (n+k) :=
  Binary.move (loaded v) rfl a

theorem atGate :
    let c := clock v
    let n := Binary.elapsed Tri.machine (Tri.tape v) 8
    c.P*n=timer v ∧ Binary.parse c 13 (c.row n) 8 (Tri.output v)=true ∧
    c.tap 9+↑(timer v)=d v+60 ∧ c.tap 14+↑(timer v)=d v+49 ∧
    c.tap 17+↑(timer v)=d v+43 ∧
    Tri.votes c (c.row n)=(v.c,!v.b,!v.a) := by
  have h := (advance v 8 (Tri.here v)).2.1
  dsimp only at h ⊢
  rw [(Tri.generated v).2.2] at h
  have e : (clock v).P*Binary.elapsed Tri.machine (Tri.tape v) 8=timer v := by
    rw [Tri.whenRead,timing,(fixed v).2]
    rfl
  have k := taps v
  refine ⟨e,h,by unfold shift at k;omega,by unfold shift at k;omega,by unfold shift at k;omega,?_⟩
  rw [Tri.votes,Fast.Clock.row,e,(fixed v).1,k.1,k.2.2.1,k.2.2.2,timing]
  have a (i : Int) (l : 1≤i) :
      frame (initial v) (Solo.date v) (shift v+i)=Dual.earlyRow v i := by
    have u := preserved v (Solo.date v) i l
    rw [view] at u
    rw [Dual.earlyRow]
    exact u
  rw [a _ (by decide),a _ (by decide),a _ (by decide)]
  have r := Solo.selected v _ (Solo.first v).1
  change Solo.read (Dual.earlyRow v)=v at r
  have p := congrArg Bits.a r
  have q := congrArg Bits.b r
  have z := congrArg Bits.c r
  simp only [Solo.read] at p q z
  rw [←p,←q,←z,Bool.not_not,Bool.not_not]

theorem selected :
    let c := clock v
    let j := Branch.command v
    let n := Binary.elapsed Tri.machine (Tri.tape v) j
    let s := Tri.state v j
    Binary.State c s n ∧ Binary.parse c 13 (c.row n) j s.tape=true ∧
    s.tape.head?=some true ∧
    (∀t,Dual.strobe (view v (frame c.x t))=true ↔ t%Common.cycle=c.P*n) := by
  have h := advance v _ (Branch.here v)
  dsimp only at h ⊢
  refine ⟨h.1,h.2.1,(Branch.firstGenerated v).2.1,?_⟩
  intro t
  rw [(fixed v).1,(same v t).1,Dual.select,←Branch.dateLive,(fixed v).2,(Solo.fixed v).2]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
