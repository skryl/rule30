import Rule30.MovingReelMarchTripleLine

/-! A raw bit and one earlier cell load a new Duo register.
The eastern input may end immediately after the raw bit. Both
encodings permit an arbitrary western continuation. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {m n k r s t u : Nat} {a b c d e f v h : Bool}

def pad (c d : Bool) :=
  if c then 0x7e820+1024*d.toNat else 0x61908+512*d.toNat

def pin (c : Bool) := if c then 10 else 9
def token (c d b : Bool) : Segment := ⟨21,pad c d+2^20*b.toNat⟩
def first (c d b : Bool) := b ^^ (c && d)
def second (c d : Bool) := d ^^ c
def log (c d b : Bool) : List (Nat × Segment) :=
  match c,d,b with
  | false,false,false => [
    (0x3c30303,⟨24,0x9d78f7⟩),
    (0x21005c0,⟨31,0x33ef98f7⟩),
    (0xb1ffff,⟨24,0x4f98f7⟩)]
  | false,false,true => [
    (0x180c808,⟨28,0xd2978f7⟩),
    (0x302d84f,⟨29,0x141598f7⟩),
    (0x23f07ff,⟨24,0xf7d8f7⟩)]
  | false,true,false => [
    (0x1e0002f,⟨25,0x1ef98f7⟩),
    (0x243c10b,⟨28,0x74f98f7⟩),
    (0x12c67ff,⟨24,0xaf98f7⟩)]
  | false,true,true => [
    (0x2400528,⟨28,0x24598f7⟩),
    (0x24bc0f,⟨30,0x1577d8f7⟩),
    (0x151ff7f,⟨24,0x1598f7⟩)]
  | true,false,false => [
    (0xc61f07,⟨22,0x2f98f7⟩),
    (0x6061e0,⟨27,0x74f98f7⟩),
    (0x12c65ff,⟨24,0xaf98f7⟩)]
  | true,false,true => [
    (0x3102420,⟨28,0x4598f7⟩),
    (0x24bc39,⟨30,0x1577d8f7⟩),
    (0x151ff7f,⟨24,0x1598f7⟩)]
  | true,true,false => [
    (0x3381087,⟨24,0x3f8f7⟩),
    (0x223c23f,⟨24,0xbd98f7⟩),
    (0x23f006f,⟨24,0xf7d8f7⟩)]
  | true,true,true => [
    (0x243038e,⟨24,0x1d78f7⟩),
    (0x34c13f,⟨25,0x1ef98f7⟩),
    (0xb1e1e7,⟨24,0x4f98f7⟩)]

set_option maxHeartbeats 5600000 in
theorem accept (c d b : Bool) :
    Runs (passes 3) (token c d b) (live (first c d b) (second c d)) := by
  apply Echo.sound (ws:=log c d b)
  cases c <;> cases d <;> cases b <;> decide +kernel

theorem high (g : Has x (token c d b)) : x 20=b := by
  have a := Center.word_bit x 0 (show 20<21 by decide)
  rw [show word x 0 21=pad c d+2^20*b.toNat from g] at a
  have l : (pad c d+2^20*b.toNat).testBit 20=b := by
    cases c <;> cases d <;> cases b <;> decide +kernel
  rw [l] at a
  exact a.symm

theorem low (g : Has x (token c d b)) : x (pin c)=d := by
  have a := Center.word_bit x 0 (show pin c<21 by cases c <;> decide)
  rw [show word x 0 21=pad c d+2^20*b.toNat from g] at a
  have l : (pad c d+2^20*b.toNat).testBit (pin c)=d := by
    cases c <;> cases d <;> cases b <;> decide +kernel
  rw [l,Int.zero_add] at a
  exact a.symm

theorem next (g : Has x (token c d b)) (w : West x (route (passes 3) p)) :
    West (station x 3) p ∧ Has (station x 3) (live (first c d b) (second c d)) :=
  accept c d b w g

def edit (x : Row) (j : Int) (e : Bool) : Row := fun i=>if i=j then e else x i

theorem influence (g : Has x (token c d b)) (w : West x (route (passes 3) p)) (e : Bool) :
    West (station (edit x 20 e) 3) p ∧
    Has (station (edit x 20 e) 3) (live (first c d e) (second c d)) := by
  apply next (c:=c) (d:=d) (b:=e)
  · have a : word x 0 20=pad c d := by
      rw [←cropped x 0 20 21 (by decide),show word x 0 21=pad c d+2^20*b.toNat from g]
      cases c <;> cases d <;> cases b <;> decide +kernel
    change word _ 0 21=pad c d+2^20*e.toNat
    rw [show 21=20+1 by decide,joined,Center.words_equal (y:=x) (b:=0) (n:=20)
      (fun _ l=>by rw [edit,if_neg (by omega)]),a]
    simp [word,edit]
  intro j l
  rw [edit,if_neg (by omega),w _ l]

end Rule30.Coupler.Fresh
