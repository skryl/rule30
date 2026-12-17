import Rule30.BobbinLogicGrowth

/-! Stop the abstract controller proof at the first pass whose
framed length crosses a prescribed threshold. The resulting source
sweep is proportionally long and already finished by a linear date.
There is no change to either source trajectory. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def LargeSweep (P : Word) (x : CTS.Config (Shape.table P)) (k limit : Nat) :=
  ∃t u,iterateSource CTS.next x t=state P u [] ∧ t+8*u.length≤limit ∧
    k≤2*u.length ∧ 7*u.length<2*weight P u

def Paced (P : Word) (x : CTS.Config (Shape.table P)) :=
  ∃D,0<D ∧ ∃k₀,∀k,k₀<k → LargeSweep P x k (D*k)

variable {α : Type} (a : Alphabet α) (c : Controller α) {w : List α}

private theorem crossing (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (live : ¬Halts (Track.step c) (·=[]) w) (k j s : Nat) (v : List (Sym α))
    (start : iterateSource CTS.next (a.first c w) s=a.loaded c v)
    (rep : Packed true (iterateSource (Track.step c) w j) v)
    (pos : 0<v.length) (small : v.length<k) (date : s≤speed a c*v.length) :
    LargeSweep (a.program c) (a.first c w) k (2*speed a c*k) := by
  have alive (i : Nat) : iterateSource (Track.step c) w i≠[] := fun h => live ⟨i,h⟩
  generalize h : k-v.length=r
  induction r using Nat.strongRecOn generalizing v j s with
  | ind r ih =>
    have g : kind c (iterateSource (Track.step c) w j)≠.halt := by
      intro e
      exact alive (j+1) (by rw [iter_next,Track.step,e])
    obtain ⟨v',q,next⟩ := trace c (a.extra c) ne (safe j (alive j)) rep
    obtain ⟨d,i,u,dt,move,visit,finish,heavy,grow,big⟩ := pass a c q rfl g pos
    have advance : s+d≤speed a c*(v.length*2) := by rw [←Nat.mul_assoc];omega
    by_cases large : k≤v'.length
    · refine ⟨s+i,u,by rw [Code.plus,start,visit],?_,Nat.le_trans large big,heavy⟩
      have b := Nat.mul_le_mul_left (speed a c) (Nat.le_of_lt small)
      rw [Nat.mul_assoc]
      omega
    exact ih (k-v'.length) (by omega) (j+1) (s+d) v' (by rw [Code.plus,start,move])
      (by rw [iter_next];exact next g) (by omega) (by omega)
      (Nat.le_trans advance (Nat.mul_le_mul_left _ grow)) rfl

theorem paced (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (live : ¬Halts (Track.step c) (·=[]) w) :
    Paced (a.program c) (a.first c w) := by
  have present : w≠[] := fun h => live ⟨0,h⟩
  let v := Track.mark true w++[Sym.last]
  refine ⟨2*speed a c,Nat.mul_pos (by decide) (speed_pos _ _),v.length,?_⟩
  intro k l
  exact crossing a c ne safe live k 0 0 v rfl (Track.initial present)
    (by simp [v]) l (Nat.zero_le _)

theorem pacedBinary {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (h : ¬Halts (Two.step p) (Two.stopped p) s) :
    Paced (Binary.payload p) (CTS.initial (Binary.source p) (Binary.input p s)) := by
  obtain ⟨safe,ok⟩ := Weave.Counter.Small.correct p s
  exact paced (Weave.Counter.Small.symbols n) (Weave.Counter.Small.machine p)
    (Weave.Counter.Small.nonempty p) safe (fun z => h (ok.mp z))

theorem pacedFixed {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (h : ¬Halts (Two.step p) (Two.stopped p) s) :
    Paced Fixed.P (Fixed.beginState p s) :=
  pacedBinary Universal.program (Universal.initial p s) (fun z => h ((Universal.fixed p s).mp z))

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
