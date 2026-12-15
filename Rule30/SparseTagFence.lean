import Rule30.SparseTagPad
import Rule30.HiddenTilePacket

/-!
A finite right-end test. Near a live frame the cold area covers
at least K sites, or the pin has already advanced far beyond them.
Either condition bounds both the input size and the physical age
from any visible run of 128 zeros. The bound helps only the reader.
-/
namespace Rule30.SparseTag.Preview

open HiddenTile
open HiddenTile.Pace (Cold Piece body phase Installed ticks offset)
open HiddenTile.Balance (payload launch pieces raw line port)
open Ruler (frame)

def Blank (x : Row) (q : Nat) := ∀ i : Nat, i<128 → x (↑q+↑i)=false

theorem active (b : Piece) : ∀ t : Fin 17, ∃ k : Fin 10, (Pace.body b t.val).testBit k.val=true := by
  have h : ∀ t : Fin 17, ¬∀ k : Fin 10, (Pace.body b t.val).testBit k.val=false := by
    cases b <;> decide +kernel
  intro t
  apply Classical.byContradiction
  intro z
  exact h t (fun k => Bool.eq_false_iff.mpr (fun e => z ⟨k,e⟩))

theorem filled {x : Row} {j : Int} {p : Nat} {bs : List Piece}
    (h : Cold x j p bs) (i : Int) (lo : j-↑(Pace.width bs)≤i) (hi : i+112≤j) :
    ∃ k : Nat, k<128 ∧ x (i+↑k)=true := by
  induction bs generalizing j p with
  | nil => rw [Pace.width] at lo;omega
  | cons b bs ih =>
    rw [Pace.width] at lo
    rw [Cold] at h
    by_cases g : i+112≤j-↑(Pace.span b)
    · exact ih h.2 (by omega) g
    have u : 10≤Pace.span b ∧ Pace.span b≤102 := by cases b <;> decide
    obtain ⟨k,z⟩ := active b ⟨p%17,by omega⟩
    have e := h.1 k.val (by omega)
    simp only [Pace.body,Nat.mod_mod] at e z
    refine ⟨(j-↑(Pace.span b)+↑k.val-i).toNat,by omega,?_⟩
    rw [show i+↑(j-↑(Pace.span b)+↑k.val-i).toNat=
      j-↑(Pace.span b)+↑k.val by omega,e,z]

theorem front {u v : Bits} {k t : Nat} (a : u.length=k) (b : v.length=k)
    (l : t≤512*k) :
    ∃ j p rest, Cold (Ruler.frame (raw k (u++v)) t) j p rest ∧
      j-↑(Pace.width rest)=port k (u++v).length-76 ∧ 1140*↑k+56≤j+↑t := by
  let tail := payload v++(Balance.blanks (17*k)++Balance.tail)
  have e : Balance.pieces k (u++v)=payload u++tail := by
    unfold Balance.pieces line Balance.part tail
    rw [Balance.payload_append]
    simp only [List.append_assoc]
  have s := Balance.installed k (u++v)
  have f := (Balance.layout k (u++v)).2
  rw [e] at s f
  rw [Pace.width_append] at f
  have y := Balance.shape u 0
  simp only [Balance.part,Balance.blanks,List.replicate_zero,List.append_nil] at y
  obtain ⟨j,p,r,c,g,z,_⟩ := s.slice t (by omega)
  refine ⟨_,_,_,c,?_,?_⟩
  · rw [Pace.width_append];omega
  unfold launch port Balance.time at z
  rw [List.length_append] at z
  omega

variable {w : Bits} {x : Row} {t q : Nat}

theorem Intact.covered (h : Intact w x) (l : t≤512*capacity w)
    (a : Blank (run x t) q) : capacity w≤q := by
  apply Nat.le_of_not_gt
  intro b
  have r := room w
  have s := size w
  have u : ∃ j p rest, Cold (Ruler.frame (raw (capacity w) (packets w)) t) j p rest ∧
      j-↑(Pace.width rest)=port (capacity w) (packets w).length-76 ∧
      1140*↑(capacity w)+56≤j+↑t := by
    have e := front (u:=(packets w).take (capacity w)) (v:=(packets w).drop (capacity w))
      (by rw [List.length_take];omega) (by rw [List.length_drop];omega) l
    rwa [List.take_append_drop] at e
  obtain ⟨j,p,rest,c,g,f⟩ := u
  have bound : port (capacity w) (packets w).length≤↑q-↑t := by
    unfold port Balance.time;omega
  obtain ⟨i,hi,e⟩ := filled c (↑q-↑t) (by omega) (by omega)
  rw [←Balance.upper _ _ _ _ (by omega),Ruler.frame,show (q:Int)-↑t+↑i+↑t=↑q+↑i by omega] at e
  have d := a i hi
  rw [h.agree _ _ (by unfold fence;omega)] at d
  exact Bool.false_ne_true (d.symm.trans e)

theorem Intact.spread (h : Intact w x) (s : ¬Reaches (CTS.initial program w))
    (a : Blank (run x t) q) : t<lock w+9*(q+4) := by
  apply Nat.lt_of_not_ge
  intro b
  let n := q/2+4
  have l : lock w+9*n≤t := by unfold n;omega
  have e := Plan.Pinned.spread (h.pin s) n (t-(lock w+9*n))
  rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le l] at e
  have m : -7+2*(n:Int)=↑q+↑(1-q%2:Nat) := by unfold n;omega
  rw [m,a _ (by omega)] at e
  contradiction

def edge (w : Bits) := fence w+2*w.length+2

theorem Intact.radius (h : Intact w x) {d : Nat} (p : prior w d)
    (a : Blank (run x (age w.length d)) q) :
    edge w+age w.length d≤30000*(q+1) := by
  have r := room w
  unfold edge fence
  rcases times w d with l|l
  · have := h.covered l a
    omega
  have g : ¬Reaches (CTS.initial program w) := by
    intro u
    have := timely p u
    omega
  have e := h.spread g a
  rw [lockAt] at e
  omega

end Rule30.SparseTag.Preview
