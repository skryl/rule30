import Rule30.ForwardLoomTrioWalker
import Rule30.HiddenTileHollyNineSevenEdit

/-! The first successful high acts on a live register. A single
site edit just before that command vetoes the first stationary hit
while preserving the entire control supply, including the high. -/
namespace Rule30.ForwardLoom.Trio.Gates
open HiddenTile.Holly (Phase data)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (Word)
open Spur (Bits)
set_option Elab.async false

variable {b : Bits} {x : Row} {P w : Word} {k : Nat}

theorem stored (g : Ready x b) (k : Nat) :
    Aligned (run x (stride*k)) (control b) (8*k) (encode (read b k)) := by
  have u := Aligned.after g (8*k)
  rwa [Nat.zero_add,computed,orbit,show period*(8*k)=stride*k by unfold period stride;omega] at u

theorem raise {f : Feed} {n : Nat} (h : Aligned x f n 3) :
    x 7=false ∧ Aligned (Bobbin.high x) f n 0 ∧ ∀j,j≠7 → Bobbin.high x j=x j := by
  refine ⟨(h.word 7 (by decide)).symm,?_,Bobbin.one _⟩
  constructor
  · intro j l
    rw [Bobbin.one _ _ (by omega),h.base _ l]
  intro j l
  change j<8 at l
  have e : ∀r : Fin 8,(data 0).testBit r.val=
      (if (0:Int)+↑r.val=7 then true else (data 3).testBit r.val) := by decide
  rw [Bobbin.high,e ⟨j,l⟩,h.word j (by change j<10;omega)]

theorem probe_at {i : Phase} (h : Aligned x (control b) (8*k) i) :
    detector.fires (run x 952) ↔ i=4 := by
  rw [(Seven.rebased h).detect]
  constructor
  · rintro ⟨n,d,e⟩
    have z : n=0 := by unfold anchor period at d;omega
    subst n
    rw [Seven.shifted,Nat.add_zero,probe,state,mark] at e
    exact e
  intro e
  exact ⟨0,rfl,by rw [Seven.shifted,Nat.add_zero,probe,state,mark,e]⟩

theorem effect (v : b k=true) {i : Phase} (h : Aligned x (control b) (8*k) i) :
    detector.fires (run x (stride+952)) ↔ state (gate true) 0 i 8=4 := by
  have u := h.after 8
  have e (n : Nat) (l : n≤8) :
      state (control b) (8*k) i n=state (gate true) 0 i n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),control,show (8*k+n)/8=k by omega,
        show (8*k+n)%8=n by omega,v,Nat.zero_add]
  rw [e _ (by decide),orbit,←Nat.mul_succ] at u
  rw [run_add]
  exact probe_at u

theorem triggered (h : read b (k+1)=none) (u : read b k≠none) :
    b k=true ∧ encode (read b k)=3 := by
  rw [read] at h
  cases e : read b k with
  | none => contradiction
  | some z =>
    rw [e] at h
    have q : ∀r : Fin 4,∀a d : Bool, change (some (r,a)) d=none →
        d=true ∧ encode (some (r,a))=3 := by decide +kernel
    exact q z.1 z.2 _ h

theorem causal (g : Ready x b) (c : Clock P w b)
    (h : ∃i,k=i+20 ∧ triple b i) (l : ¬seen b k) :
    let y := run x (stride*k)
    y 7=false ∧ (∀j,j≠7 → Bobbin.high y j=y j) ∧
    detector.fires (run y (stride+952)) ∧ ¬detector.fires (run (Bobbin.high y) (stride+952)) := by
  obtain ⟨a,d⟩ := (c.first k).mpr ⟨h,l⟩
  obtain ⟨v,z⟩ := triggered a d
  have r := stored g k
  rw [z] at r
  obtain ⟨i,e,m⟩ := raise r
  exact ⟨i,m,(effect v r).mpr (by decide +kernel),
    fun f => (by decide +kernel : state (gate true) 0 0 8≠4) ((effect v e).mp f)⟩

theorem repeats_after (g : Ready x b) (c : Clock P w b) (h : seen b k) (n : Nat) :
    detector.fires (run x (stride*(k+n)+952)) ∧
    run x (stride*(k+n)+1438) sensor=false := by
  have e := stays ((c.exact k).mpr h) (Nat.le_add_right k n)
  exact ⟨(reported g _).2.mpr ⟨_,rfl,e⟩,(level g _).mpr e⟩

end Rule30.ForwardLoom.Trio.Gates
