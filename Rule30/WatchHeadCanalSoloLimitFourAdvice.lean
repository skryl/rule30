import Rule30.WatchHeadCanalSoloLimitFourControl

/-! A one-cell variation does not suffice to turn the second of
three empty checks into a high. These masks guard the only difficult
case, a change in the first site following the initial aperture. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

def candidate (p : Nat) := [0,7,9,11,15,16,25,27,31].contains p
def bad (y : Nat) :=
  ![0xab2a9c7,0x4b2a9c7,0xb2a9c7,0x9f2a9c7,0x2b2a9c7,0x9b2a9c7,0xdb2a9c7,0x7b2a9c7].contains y
def middle (y : Nat) := [0x1ea9c7,0xb1ea9c7].contains y

def advice (p y z : Nat) :=
  (!(z &&& 8191 == 0x13aa) || (candidate p && !bad (y &&& ones 28))) &&
  (!(z &&& 8191 == 0x3aa) || decide (rank p ≠ 2) || middle (y &&& ones 28))

theorem certified : ∀p : Fin 32,(rows p.val).all
    (fun r => r.2.all (advice p.val r.1))=true := by decide +kernel

def mode (p u : Nat) := (if p=14 then (0x8802080080022:Nat) else 0x800890089000981).testBit u

def keep (hit : Bool) (y : Nat) :=
  if hit then bad (y &&& ones 28) else !middle (y &&& ones 28)

def kept (p : Nat) (hit : Bool) := ((rows p).map Prod.fst).filter (keep hit)

def excludes (p u : Nat) :=
  let b := mode p u
  let q := p+b.toNat
  Steer.Cone.anyOf 44 (join 1 38 (source q) u) 11 28 (kept q b)

theorem joint14 : ∀u : Fin 64,excludes 14 u.val=true := by decide +kernel
theorem joint30 : ∀u : Fin 64,excludes 30 u.val=true := by decide +kernel

variable {x : Row} {j : Int}

def extra (x : Row) (j : Int) := Plan.Packed.pack (fun i : Nat => x (j+40+i)) 6

theorem sameMiddle {a b : Nat}
    (u : Has x j 28 a) (v : Has x j 28 b) :
    a &&& ones 28=b &&& ones 28 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Plan.Packed.ones_bit]
  by_cases l : i<28
  · rw [u _ l,v _ l]
  simp [l]

theorem guard (h : Miss x j) {u : Nat} (e : extra x j=u)
    (b : Bool) {a : Nat} (g : Has (run x 11) (j+13) 28 a)
    (t : Steer.Cone.anyOf 44 (join 1 38 (source (label x j)) u) 11 28 (kept (label x j) b)=true) :
    keep b a=true := by
  have w : Has x (j+2+↑(38:Nat)) 6 u := by
    rw [←e]
    intro i hi
    simp [extra,Plan.Packed.pack_bit,hi]
    congr 1;omega
  obtain ⟨v,hv,f⟩ := Steer.Cone.choices (h.sourceBits.append w) t
  rw [show j+2+↑(11:Nat)=j+13 by omega] at f
  have c := (List.mem_filter.mp hv).2
  unfold keep at c ⊢
  rw [sameMiddle g f]
  exact c

theorem Miss.screen (h : Miss x j) :
    ∃y z,Has (run x 11) (j+13) 28 y ∧ Has (run x 22) (j+24) 18 z ∧
      advice (label x j) y z=true := by
  let p := label x j
  have c : valid p (rows p)=true := checked ⟨p,low _ _⟩
  rw [valid,Bool.and_eq_true] at c
  obtain ⟨y,m,b⟩ := Steer.Cone.choices h.sourceBits c.1
  obtain ⟨r,e,rfl⟩ := List.mem_map.mp m
  have v := List.all_eq_true.mp c.2 r e
  rw [Bool.and_eq_true] at v
  obtain ⟨z,g,u⟩ := Steer.Cone.choices b v.1
  rw [←run_add,show j+2+↑(11:Nat)+↑(11:Nat)=j+24 by omega] at u
  have t : (rows p).all (fun r => r.2.all (advice p r.1))=true := certified ⟨p,low _ _⟩
  have a := List.all_eq_true.mp (List.all_eq_true.mp t r e) z g
  rw [show j+2+↑(11:Nat)=j+13 by omega] at b
  exact ⟨r.1,z,b,u,a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
