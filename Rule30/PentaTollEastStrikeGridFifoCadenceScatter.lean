import Rule30.PentaTollEastStrikeGridFifoCadenceRays

/-! Header bit k is initially at 8+6k². Its sample at tick 3k has
a clear eastern half-cone. The silence used in this proof is confined
to the finite header itself, leaving the literal queue intact. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track.Latch.Fixed (word)
open Overlay (mounted)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1300

theorem gap (k : Nat) : cell k+6*k<cell (k+1) := by
  rw [cell,cell,Nat.mul_succ,Nat.mul_succ,Nat.add_mul]
  omega

theorem growing {k n : Nat} (h : k≤n) : cell k≤cell n :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 6 h) h

theorem apart {i k : Nat} (a : cell k≤cell i) (b : cell i≤cell k+6*k) : i=k := by
  rcases Nat.lt_trichotomy i k with l|l|l
  · have := growing (show i+1≤k from l)
    have := gap i
    omega
  · exact l
  have := growing (show k+1≤i from l)
  have := gap k
  omega

def scatter (w : Word) := List.ofFn fun j : Fin (cell w.length) =>
  (List.range w.length).any fun i => (cell i == j.val) && w[i]?.getD false

theorem extent (w : Word) : (scatter w).length=cell w.length := List.length_ofFn

theorem atCell (w : Word) (j : Nat) (l : j<(scatter w).length) :
    (scatter w)[j]=true ↔ ∃i,i<w.length ∧ cell i=j ∧ w[i]?.getD false=true := by
  simp only [scatter,List.getElem_ofFn,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,beq_iff_eq]

theorem source (P w u : Word) (k : Nat) (a : k<u.length) :
    mounted P w (scatter u) (8+↑(cell k))=u[k] := by
  have l : cell k<(scatter u).length := by
    rw [extent]
    have := growing (show k+1≤u.length from a)
    have := gap k
    omega
  rw [Overlay.appears P w _ _ l]
  apply Bool.eq_iff_iff.mpr
  rw [atCell u _ l]
  constructor
  · rintro ⟨i,_,h,b⟩
    have eq : i=k := apart (by omega) (by omega)
    rw [eq,List.getElem?_eq_getElem a] at b
    exact b
  intro h
  exact ⟨k,a,rfl,by rw [List.getElem?_eq_getElem a];exact h⟩

theorem gapBlank (P w u : Word) (k : Nat) (a : k<u.length) (j : Int)
    (lo : 8+↑(cell k)<j) (hi : j≤8+↑(cell k)+6*k) :
    mounted P w (scatter u) j=false := by
  have t := growing (show k+1≤u.length from a)
  have y := gap k
  have l : (j-8).toNat<(scatter u).length := by rw [extent];omega
  have f := Overlay.appears P w (scatter u) _ l
  rw [show 8+↑(j-8).toNat=j by omega] at f
  rw [f]
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨i,_,z,_⟩ := (atCell u _ l).mp e
  have g : i=k := apart (by omega) (by omega)
  rw [g] at z
  omega

theorem isolated (x : Row) (t : Nat) (i : Int)
    (h : ∀j,i<j → j≤i+2*t → x j=false) :
    run x t (i+↑t)=x i := by
  induction t generalizing i with
  | zero => rw [run,Int.natCast_zero,Int.add_zero]
  | succ t ih =>
    have a := ih i (by intros;apply h <;> omega)
    have b := ih (i+1) (by intros;apply h <;> omega)
    have c := ih (i+2) (by intros;apply h <;> omega)
    rw [h (i+1) (by omega) (by omega)] at b
    rw [h (i+2) (by omega) (by omega)] at c
    rw [run,Rule30.step,show i+↑(t+1:Nat)-1=i+↑t by omega,a,
      show i+↑(t+1:Nat)+1=i+2+↑t by omega,c,
      show i+↑(t+1:Nat)=i+1+↑t by omega,b,localRule]
    simp

theorem sample (P w u : Word) (k : Nat) (a : k<u.length) :
    trace (mounted P w (scatter u)) (3*k)=u[k] := by
  rw [trace,header,isolated,source _ _ _ _ a]
  exact fun j l h => gapBlank P w u k a j l (by omega)

theorem square (n : Nat) : cell (2*n+3)≤100*2^(n+1) := by
  have h : ∀k,6*(2*(k+1)+3)*(2*(k+1)+3)=6*(2*k+3)*(2*k+3)+48*k+96 := by
    intro k
    rw [show 2*(k+1)+3=2*k+3+2 by omega,Nat.mul_add 6 (2*k+3) 2,Nat.mul_add _ (2*k+3) 2,Nat.add_mul]
    omega
  induction n with
  | zero => decide
  | succ n ih =>
    rw [cell,h,Nat.pow_succ 2 (n+1)]
    rw [cell] at ih
    have : n+1<2^(n+1) := Nat.lt_two_pow_self
    omega

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def field := scatter (Overlay.start p s)

theorem fits : (field p s).length≤(word p s).length := by
  have f : (Track.Latch.Fixed.cells p s).length=2^((Universal.number p s).log2+1) := by
    rw [Track.Latch.Fixed.cells,Weave.Counter.Small.input,List.length_map,Weave.Counter.compact,
      Weave.Counter.length,Weave.Counter.width,Weave.Counter.level]
    rw [show (Universal.initial p s).y=0 from rfl,Nat.max_zero];rfl
  rw [field,extent,word,TrackLyric.Half.full _ _ _ (Startup.localStart p s),
    Startup.exactStride,TrackLyric.Sender.magnitude,f]
  exact Nat.le_trans (growing (Overlay.compact (Universal.number p s)))
    (Nat.le_trans (square _) (by omega))

def machine := Overlay.packedBoard Track.Latch.Fixed.P (word p s) (field p s) (fits p s)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
