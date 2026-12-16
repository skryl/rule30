import Rule30.CopperEchoRig

/-! Both exteriors are fixed across all programs, inputs, branch bits and numbers of missed marker generations. -/
namespace Rule30.Copper.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks zeros)
open Atlas (large span)
set_option maxRecDepth 4096
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
open Track (Fixture)
variable (p : Program) (w : Word) (a : Bool) (n : Nat)
def A (v : Word) := v[0]?.getD false
def selected (v : Word) := (rig p v.tail (A v) n).layout
def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := Dart.first (selected p n w) (A w)+1
  data w :=
    let s := selected p n w
    let a := A w
    let b := true
    List.ofFn fun i : Fin (Dart.final s a-Dart.first s a).toNat => s.seed a b (Dart.first s a+1+↑i.val)


theorem assembled (w : Word) :
    (encoding p n).row w=(selected p n w).seed (A w) true := by
  let s := selected p n w
  let a := A w
  let b := true
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤Dart.first s a
  · rw [if_pos (show i<Dart.first s a+1 by omega),Queue.Tower.Sentry.Canal.wall_read]
    have z := Dart.left s a b (Dart.first s a+1-i-1).toNat
    rw [show Dart.first s a-↑(Dart.first s a+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (show ¬i<Dart.first s a+1 by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    change s.seed a b (Dart.first s a+1+↑(i-(Dart.first s a+1)).toNat)=s.seed a b i
    rw [show Dart.first s a+1+↑(i-(Dart.first s a+1)).toNat=i by omega]
  rename_i z
  simp only [List.length_ofFn] at z
  change ¬(i-(Dart.first s a+1)).toNat<(Dart.final s a-Dart.first s a).toNat at z
  have r : Dart.final s a<i := by omega
  rw [s.support a b i r];simp [Period.read]


theorem installed :
    (encoding p n).row (a::w)=(rig p w a n).seed := by
  rw [assembled];rfl
open Watched (alarm)

theorem first :
    let z := rig p w false n
    First z.seed 0 z.date ∧ Broken (run z.seed) 0 (z.date+1) := by
  let z := rig p w false n
  have h := z.layout.reported false true rfl
  exact ⟨h.1,h.2.2⟩

theorem quiet :
    let z := rig p w true n
    (∀t,¬hit (run z.seed t) 0) ∧ ¬Failed (run z.seed) 0 :=
  (rig p w true n).layout.silent

theorem zero : (rig p w a n).time 0=0 := by
  simp [Fixture.time,Fixture.strobe,Queue.Binary.elapsed,state,iterateSource,CTS.initial]

theorem increasing (i j : Nat) (h : i<j) :
    (rig p w a n).time i<(rig p w a n).time j :=
  (rig p w a n).rising _ _ h (liveAll p w a j)

theorem afterWrite (i : Nat) (l : i≤3) :
    (rig p w a n).time i<(rig p w a n).date := by
  let z := rig p w a n
  have y : z.index=tryAt p w n := rfl
  have t : i<z.index := by rw [y,tryAt];have := many p w (n+1);omega
  have h : z.time i<z.book := increasing p w a n _ _ t
  have d : z.tick≤z.date := by
    change z.tick≤z.tick+z.delay+(Dart.latency (z.layout.g z.a)+129*z.links)
    omega
  exact Nat.lt_of_lt_of_le (Nat.lt_trans h z.before) d

end Rule30.Copper.Echo
