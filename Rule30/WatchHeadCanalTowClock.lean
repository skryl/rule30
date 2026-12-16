import Rule30.WatchHeadCanalTowTest

/-! Mount the same five-rule moving clock at arbitrary distance
from the fixed station. The only upper suffixes are Harbor's three. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
open Fast (Top Clock)
open Flare.Retry
open Compass.Pulse (Word)
open Unison (bobbin)
open Watched.Control.Motion.Vault (Ray.walk)
open Quick.Seven.Library
set_option maxRecDepth 36000
set_option maxHeartbeats 9000000
set_option Elab.async false

variable (n : Nat) (u : Word)

def source : Row := fun i => if i<entry 768 n then false
  else (Harbor.fuel u.head?).testBit (i-entry 768 n).toNat

def board := stage 768 n (source n u)

theorem raw : Top (source n u) (entry 768 n) (Harbor.fuel u.head?) := by
  intro i
  rw [source,if_neg (by omega),show (entry 768 n+↑i-entry 768 n).toNat=i by omega]

theorem extent : Top (board n u) (entry 768 n) (Harbor.fuel u.head?) := by
  intro i
  rw [board,upper _ _ _ _ (by omega),raw n u i]

theorem prepare (j : Nat) :
    Ruler.frame (board n u) (2^j) (Anchor.inspect (2^j))≠
      board n u (Anchor.inspect (2^j)) := by
  have h := Anchor.changed (Anchor.prepared 0) j
  have e := Anchor.deep (2^j)
  have k : 0≤(↑(2^j:Nat):Int) := Int.ofNat_nonneg _
  have d := (length 768 n).2.1
  have lo (i : Int) (l : i<0) : board n u i=Anchor.put 0 i := by
    rw [board,lower _ _ _ _ (by omega),(Anchor.prepared 0).below _ l]
  have f : Ruler.frame (board n u) (2^j) (Anchor.inspect (2^j))=
      Ruler.frame (Anchor.put 0) (2^j) (Anchor.inspect (2^j)) :=
    light_cone (fun i _ _ => lo i (by omega))
  rw [f,lo _ (by omega)]
  exact h

def clock : Clock where
  x := board n u
  d := entry 768 n+↑(12:Nat)
  P := 256
  E := Queue.launch 0 (Unison.input u)
  H := by
    apply (extent n u).returns (k:=12)
    generalize u.head?=v
    rcases v with (_|(_|_)) <;> decide +kernel
  B j := (entry 768 n+↑(12:Nat)-Anchor.inspect (2^(8+j))).toNat
  L j := by
    have s := Anchor.deep (2^(8+j))
    have d := (length 768 n).2.1
    unfold bound at d
    have b : 0≤(↑(2^(8+j):Nat):Int) := Int.ofNat_nonneg _
    rw [show 256*2^j=2^(8+j) by rw [Nat.pow_add],
      show entry 768 n+↑(12:Nat)-↑(entry 768 n+↑(12:Nat)-Anchor.inspect (2^(8+j))).toNat=
        Anchor.inspect (2^(8+j)) by unfold entry;omega]
    exact prepare n u _

theorem loaded : (clock n u).Loaded bobbin := by
  have h : (List.ofFn fun i : Fin (Fast.raw bobbin).length =>
      (Ray.walk (Harbor.fuel u.head? >>> 13) 255).testBit i.val)=Fast.raw bobbin := by
    generalize u.head?=v
    rcases v with (_|(_|_)) <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [show (clock n u).d+1=entry 768 n+↑(13:Nat) by change entry 768 n+↑(12:Nat)+1=_;omega]
  exact ((extent n u).higher 13).run 255 i.val

theorem positions :
    (clock n u).tap 4+↑(768:Nat)=port 768 n+2 ∧
    (clock n u).tap 5+↑(768:Nat)=port 768 n := by
  have f : (clock n u).tap 4=entry 768 n+↑(2:Nat) := by
    apply (clock n u).locate ((extent n u).higher 2) 4
    change Ray.walk (Harbor.fuel u.head? >>> 2) (256*2^4)=_
    generalize u.head?=v
    rcases v with (_|(_|_)) <;> decide +kernel
  have g : (clock n u).tap 5=entry 768 n+↑(0:Nat) := by
    apply (clock n u).locate ((extent n u).higher 0) 5
    change Ray.walk (Harbor.fuel u.head? >>> 0) (256*2^5)=_
    generalize u.head?=v
    rcases v with (_|(_|_)) <;> decide +kernel
  rw [f,g,entry]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
