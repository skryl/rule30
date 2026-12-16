import Rule30.QuickStopCadenceEdgeData0
import Rule30.QuickStopFreeFreshPath

/-! An interval with no low reading must follow a finite graph. Only the seven cells starting just east of the clock are needed for this initial test. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Edge

open Aperture

def sig (x : Row) := low x%128
def line (x : Row) (r : Nat) := ∀ t<r,run x t 0=(0x66f:Nat).testBit (t%11)
def ready (z : Nat) := Map.Wave.cold z && z.testBit 0

def High (x : Row) (r : Nat) :=
  line x r ∧ ∀ t,t≤r → t%11=0 → ready (sig (run x t))=true

abbrev Enter (z : Nat) :=
  ready z=true → start z<g7.size ∧ g7.phase (start z)=0 ∧ g7.word (start z)=z

abbrev EdgeCheck (i : Nat) (u : Bool) :=
  let a := g7.phase i
  let b := (a+1)%11
  let z := g7.word i
  let j := g7.road i u
  let y := Watched.tick ((0x66f:Nat).testBit a) (entry 7 z u) % 128
  (b=0 → ready y=true) →
    j<g7.size ∧ g7.phase j=b ∧ g7.word j=y

private theorem enter : ∀ i : Fin 128,Enter i.val := by decide +kernel
private theorem edge : ∀ i : Fin g7.size,∀ u : Bool,EdgeCheck i.val u := by decide +kernel

variable {x : Row} {r t i : Nat}

theorem beginAt (q : High x r) : At g7 x 0 (start (sig x)) := by
  have l : sig x<128 := Nat.mod_lt _ (by decide)
  obtain ⟨u,v,m⟩ := enter ⟨_,l⟩ (q.2 0 (by omega) rfl)
  dsimp only at u v m
  refine ⟨u,v,?_,?_⟩
  · rw [m]
    exact l
  rw [m]
  intro j e
  change j<7 at e
  rw [sig,show 128=2^7 by decide,←Agree.truncate _ _ _ e,low_bit _ (by omega)]
  rfl

theorem advance (q : High x r) (s : At g7 x t i) (l : t+1≤r) :
    At g7 x (t+1) (g7.road i (outside g7 x t)) := by
  have p := s.extend.step
  rw [q.1 t l] at p
  let y := Watched.tick ((0x66f:Nat).testBit (t%11))
    (entry 7 (g7.word i) (outside g7 x t)) % 128
  have m : Upper (run x (t+1)) 7 y := Map.trim p (by decide) rfl
  have e := edge ⟨i,s.lt⟩ (outside g7 x t)
  dsimp only [EdgeCheck] at e
  rw [s.phase,show (t%11+1)%11=(t+1)%11 by omega] at e
  have v : sig (run x (t+1))=y := by
    change low _ %2^7=_
    rw [m.equal (by decide) (by decide)]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0<128))
  have f (z : (t+1)%11=0) : ready y=true := by rw [←v];exact q.2 _ l z
  obtain ⟨h,u,b⟩ := e f
  refine ⟨h,u,?_,?_⟩
  · rw [b];exact Nat.mod_lt _ (by decide)
  rw [b];exact m

def walk (x : Row) : Nat → Nat
  | 0 => start (sig x)
  | t+1 => g7.road (walk x t) (outside g7 x t)

theorem path (q : High x r) : Path g7 x 0 r := by
  refine ⟨walk x,?_⟩
  intro t _ l
  refine ⟨?_,fun _ => rfl⟩
  induction t with
  | zero => exact beginAt q
  | succ t ih => exact advance q (ih (by omega) (by omega)) (by omega)

end Rule30.Quick.Stop.Free.Port.Cadence.Edge
