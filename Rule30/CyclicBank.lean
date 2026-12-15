import Rule30.Plan.Packed
import Rule30.Front
import Rule30.Simulation

/-! A 272-cell record for a cyclic-tag appendant bank. Each record
has an independently editable presence bit and a disjoint payload
mask. All four variants concatenate freely. Every 17 ticks the
entire bank recurs 17 cells farther east. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

structure Record where
  present : Bool
  high : Bool
  deriving DecidableEq, Repr

abbrev Bank := Int → Record

def lane (a : Record) := 2*a.present.toNat+a.high.toNat
def tile : Nat := 0xa5af0a00ffaf5afaf5ffa00505a5aa3a55faaa5aaaa5aa05f0a05f0a0055fa0af0f0ffff000f0f0f0000fff000f0000f000ff000ff0000fff000f0000f000ff000ff0000fff000f0000f000ff000ff0000fff000f0000f000ff000ff0000fff000f0000f000ff000ff0000fff000f0000f000ff000ff0000fff000f0000f00ffff0ffff0ff00f0f0
def raw (a : Record) (k : Nat) := bit 4 tile k (lane a)
def row (s : Bank) : Row := fun j => raw (s (-(j/272))) (j%272).toNat
def Loaded (x : Row) (s : Bank) (d : Int) :=
  ∀ (i : Int) (k : Nat), k<272 → x (d-272*i+k)=raw (s i) k

def layers : Nat → Nat
  | 0 => join 4 272 tile tile
  | t+1 => update 4 (layers t)

def view (t k : Nat) (a : Record) := bit 4 (layers t) k (lane a)

theorem lane.lt (a : Record) : lane a<4 := by
  cases a;decide +revert

theorem row.ready (s : Bank) : Loaded (row s) s 0 := by
  intro i k l
  rw [row,show -( (0-272*i+↑k)/272)=i by omega,
    show ((0-272*i+↑k)%272).toNat=k by omega]

private theorem common (a b : Record) (k : Fin 160) : raw a k.val=raw b k.val := by
  cases a;cases b;decide +revert +kernel

private theorem returns : layers 17 &&& ones (4*272)=tile := by decide +kernel

variable {x : Row} {s : Bank} {d : Int}

theorem Loaded.cone (h : Loaded x s d) (i : Int) (t k : Nat)
    (fit : k+2*t<432) : run x t (d-272*i+↑t+↑k)=view t k (s i) := by
  induction t generalizing k with
  | zero =>
    rw [run,Int.natCast_zero,Int.add_zero,view,layers]
    by_cases l : k<272
    · rw [h i k l,join_left (lane.lt _) l];rfl
    rw [join_right (by omega),show d-272*i+↑k=d-272*(i-1)+↑(k-272 : Nat) by omega,
      h (i-1) _ (by omega)]
    exact common _ _ ⟨_,by omega⟩
  | succ t ih =>
    have e : view (t+1) k (s i)=localRule (view t k (s i)) (view t (k+1) (s i))
        (view t (k+2) (s i)) := update_bit _
    rw [run,step,e,←ih k (by omega),←ih (k+1) (by omega),←ih (k+2) (by omega)]
    congr 2 <;> omega

theorem Loaded.next (h : Loaded x s d) : Loaded (run x 17) s (d+17) := by
  intro i k l
  have p := lane.lt (s i)
  have w : 4*k+lane (s i)<4*272 := by omega
  have e := congrArg (fun z => bit 4 z k (lane (s i))) returns
  simp only [bit,Nat.testBit_and,ones_bit,decide_eq_true w,Bool.and_true] at e
  rw [show d+17-272*i+↑k=d-272*i+↑(17:Nat)+↑k by omega,h.cone i 17 k (by omega)]
  exact e

theorem Loaded.repeats (h : Loaded x s d) (n : Nat) :
    Loaded (run x (17*n)) s (d+17*n) := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,show d+17*↑(n+1)=d+17*↑n+17 by omega]
    exact ih.next

theorem read (s : Bank) (n : Nat) (i : Int) (t k : Nat) (fit : k+2*t<432) :
    run (row s) (17*n+t) (-272*i+↑(17*n+t)+↑k)=view t k (s i) := by
  rw [run_add,show -272*i+↑(17*n+t)+↑k=0+17*↑n-272*i+↑t+↑k by omega]
  exact ((row.ready s).repeats n).cone i t k fit

theorem returnRow (s : Bank) (n : Nat) (j : Int) :
    run (row s) (17*n) (j+17*↑n)=row s j := by
  have e := ((row.ready s).repeats n) (-(j/272)) (j%272).toNat (by omega)
  rw [show 0+17*↑n-272*(-(j/272))+↑(j%272).toNat=j+17*↑n by omega] at e
  exact e

end Rule30.CyclicBank
