import Rule30.CouplerReedFlag

/-! Increase the period multiplier by calibrating the same common
strobe count for 1300 sites. Both input alternatives use one fixed
encoding and differ at exactly the literal pin. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)
open Flag (stage count strobe epoch program input produced liveLong current Reads Contains)
open Queue.Binary (parse Move age)
open Queue.Flare.Focus.Path (live)
open Pulse (Word)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def scale (n : Nat) := Duo.calibrate (Flag.odd n) (1300+count n)

def setup (n : Nat) : Setup :=
  ⟨count n,2^600*(scale n).w,Nat.mul_pos (Nat.two_pow_pos _) (scale n).positive⟩

def travel (n : Nat) := 128*(scale n).P*epoch n

def sender (n : Nat) (b : Bool) :=
  Flag.board (setup n) b (scale n).odd (age 0 (input n b))

def choose (w : Word) := setup (Flag.index w)

def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := Flag.edge (choose w)+1
  data w := List.ofFn fun i : Fin (Flag.width (choose w)) =>
    Flag.start (choose w) (Flag.select w) (Flag.edge (choose w)+1+↑i.val)

theorem assembled (w : Word) :
    encoding.row w=Flag.start (choose w) (Flag.select w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤Flag.edge (choose w)
  · rw [if_pos (by omega),Queue.Tower.Sentry.Canal.wall_read]
    have z := Flag.phaseZero (choose w) (Flag.select w) (Flag.edge (choose w)+1-i-1).toNat
    rw [show Flag.edge (choose w)-↑(Flag.edge (choose w)+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show Flag.edge (choose w)+1+↑(i-(Flag.edge (choose w)+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,Flag.width] at a
  rw [Flag.support (choose w) (Flag.select w) i (by omega)]
  simp [Period.read]

variable (n : Nat) (b : Bool)

theorem installed : encoding.row (input n b)=Flag.start (setup n) b := by
  rw [assembled,choose,Flag.indexInput,Flag.selectInput]

theorem oneCell (i : Int) :
    encoding.row (input n false) i=
      (encoding.row (input n true) i ^^ decide (i=pin (setup n))) := by
  rw [installed,installed,Flag.oneCell]

theorem wide : 2^600∣(setup n).w := ⟨(scale n).w,rfl⟩

theorem sync : 128+travel n=span (setup n) := by
  have h := (scale n).law
  rw [show 1300+count n+1=rank (count n)+1300 by unfold rank;omega,Nat.pow_add] at h
  change 128+128*(scale n).P*epoch n=128*2^rank (count n)*2^700*(2^600*(scale n).w)
  rw [Nat.mul_assoc,Nat.add_comm,←Nat.mul_succ,Nat.succ_eq_add_one,h,
      show (2:Nat)^1300=2^700*2^600 from Nat.pow_add 2 700 600]
  simp only [Nat.mul_assoc]

theorem address : (sender n b).tap (count n+1)+↑(travel n)=31 := by
  have h : (sender n b).tap (count n+1)=pin (setup n)+128 :=
    Flag.tap (setup n) b (scale n).odd _
  rw [h,pin,←sync];omega

theorem readAt (i : Int) :
    (sender n b).row (epoch n) i=
      run (encoding.row (input n b)) (span (setup n)) (i+↑(travel n)) := by
  rw [installed,←sync,run_add];rfl

theorem tap :
    let c := sender n b
    let d := c.tap (count n+1)
    d+↑(travel n)=31 ∧ c.row (epoch n) d=b := by
  dsimp only
  rw [readAt,address,installed,Flag.received]
  exact ⟨rfl,rfl⟩

end Rule30.Coupler.Reed
