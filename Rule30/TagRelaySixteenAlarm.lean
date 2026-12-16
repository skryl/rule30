import Rule30.TagRelaySixteenScan

/-! Both seventeen-cell signatures are exact through all time.
They distinguish the sixteen delays from the same launch column. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile.Holly.Home.Four (Nibble)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join update ones)
open Rotor.Front.Pair.Compass (bit stock)
open ScanProof

variable {i : Nibble} {t : Nat}

private def saved (x : Row) : Nat → Nat
  | 0 => 0
  | t+1 => push (saved x t) (run x t 0)

private theorem shiftbit (v : Nat) (b : Bool) (j : Nat) :
    (push v b).testBit j = (v.testBit (j+1) || (b && decide (j=16))) := by
  have m : Nat.testBit 65536 j=decide (j=16) := by
    rw [show (65536:Nat)=2^16 by rfl,Nat.testBit_two_pow];simp [eq_comm]
  cases b <;> simp [push,Nat.testBit_or,Nat.testBit_shiftRight,m,Nat.add_comm]

private theorem high (x : Row) (t j : Nat) (l : 17≤j) :
    (saved x t).testBit j=false := by
  induction t generalizing j with
  | zero => simp [saved]
  | succ t ih => simp [saved,shiftbit,show j≠16 by omega,ih (j+1) (by omega)]

private theorem retained (x : Row) (t k j : Nat) (l : k≤17) (p : j<k) :
    (saved x (t+k)).testBit (17-k+j)=run x (t+j) 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [←Nat.add_assoc,saved,shiftbit]
    by_cases e : j=k
    · subst j
      rw [show 17-(k+1)+k=16 by omega,high _ _ _ (by omega)]
      simp
    rw [decide_eq_false (by omega : ¬ 17-(k+1)+j=16),Bool.and_false,Bool.or_false,
        show 17-(k+1)+j+1=17-k+j by omega]
    exact ih (by omega) (by omega)

private theorem match_bits (a b : Nat) :
    agree 17 a b=true ↔ ∀j : Nat,j<17 → a.testBit j=b.testBit j := by
  rw [agree,beq_iff_eq]
  constructor
  · intro e j l
    simpa [Nat.testBit_and,l] using congrArg (fun v => Nat.testBit v j) e
  intro e
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j<17
  · simp [Nat.testBit_and,l,e j l]
  simp [Nat.testBit_and,l]

private theorem more (a t : Nat) : evolve a (t+1)=update 1 (evolve a t) := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [evolve,ih]; rfl

private theorem frame (i : Nibble) (t j : Nat) (h : t<due i+100) (l : j≤16) :
    (evolve (packed i) t).testBit (2720-t-j)=run (install i) t (-↑j) := by
  have := timing i
  have r := (start i).after (m:=2721-t) t (by omega)
  have e := r (2720-t-j) (by omega)
  rwa [show -2720+(t:Int)+↑(2720-t-j:Nat)= -↑j by omega] at e

private theorem scanned (i : Nibble) (t : Nat) (l : t≤due i+100) :
    scan (2720-due i) (2720-t) (evolve (packed i) t) (saved (install i) t) (due i+100-t)=true := by
  induction t with
  | zero => exact passed i
  | succ t ih =>
    have w := ih (by omega)
    rw [show due i+100-t=due i+100-(t+1)+1 by omega,scan] at w
    have r := (Bool.and_eq_true _ _).mp w |>.2
    have q := frame i t 0 (by omega) (by decide)
    simp only [Nat.sub_zero,Int.natCast_zero,Int.neg_zero] at q
    rw [saved,more,←q,←Nat.sub_sub]
    exact r

private theorem observed (i : Nibble) (t : Nat) (l : t<due i+100) :
    (atRow (install i) t 17 ↔ t=due i) ∧
    (agree 17 (saved (install i) (t+1)) 1022=true ↔ t=due i+16) := by
  have b := scanned i t (by omega)
  have p := timing i
  rw [show due i+100-t=due i+100-(t+1)+1 by omega,scan] at b
  have w := (Bool.and_eq_true _ _).mp b |>.1
  simp only [Bool.and_eq_true,beq_iff_eq] at w
  constructor
  · have e := w.1
    have a : (agree 17 (evolve (packed i) t >>> (2720-t-16)) 13624=true ↔ t=due i) := by
      rw [e,beq_iff_eq]
      omega
    rw [←a,match_bits]
    constructor
    · intro h j u
      rw [Nat.testBit_shiftRight,show 2720-t-16+j=2720-t-(16-j) by omega,frame i _ _ l (by omega)]
      simpa [show 16-(16-j)=j by omega] using h (16-j) (by omega)
    intro h j u
    have r := h (16-j) (by omega)
    rwa [Nat.testBit_shiftRight,show 2720-t-16+(16-j)=2720-t-j by omega,
      frame i _ _ l (by omega)] at r
  have q := frame i t 0 l (by decide)
  simp only [Nat.sub_zero,Int.natCast_zero,Int.neg_zero] at q
  rw [saved,←q,w.2,beq_iff_eq]
  omega

private theorem quiet : ∀a : Fin 101,
    (¬∀j : Fin 17,bit (↑a.val-j.val)=Nat.testBit 13624 (16-j.val)) ∧
    (¬∀j : Fin 17,bit (↑a.val+10*j.val)=Nat.testBit 1022 j.val) := by
  decide +kernel

theorem Trigger.clear {x : Row} (h : Trigger x i) (u j : Nat) (l : 100≤u) :
    run x (due i+u) (-↑j)=bit (93+10*u-↑j) := by
  have p := timing i
  have v := HiddenTile.Ivy.secure h.arrive (u/10+1) u (by omega)
    (-↑j-↑(due i+u)) (by omega)
  rw [←Ruler.add,Ruler.frame,show -(j:Int)-↑(due i+u)+↑(due i+u)= -↑j by omega,stock] at v
  exact v.trans (bit.same (by omega))

theorem Trigger.quietRow {x : Row} (h : Trigger x i) (u : Nat) (l : 100≤u) :
    ¬ atRow x (due i+u) 17 := by
  let a : Fin 101 := ⟨(93+10*u)%101,by omega⟩
  intro p
  apply (quiet a).1
  intro j
  have r := p _ j.isLt
  rw [h.clear _ _ l] at r
  exact (bit.same (by unfold a;dsimp;omega)).trans r

theorem Trigger.quietSite {x : Row} (h : Trigger x i) (u : Nat) (l : 16≤u) :
    ¬ atSite x (due i+u) 17 := by
  let a : Fin 101 := ⟨(93+10*u)%101,by omega⟩
  intro p
  apply (quiet a).2
  intro j
  have r := p _ j.isLt
  rw [Nat.add_assoc,h.wave,tail (by omega)] at r
  exact (bit.same (by unfold a;dsimp;omega)).trans r

theorem spatial (i : Nibble) (t : Nat) : atRow (install i) t 17 ↔ t=due i := by
  by_cases l : t<due i+100
  · exact (observed i t l).1
  have v := (installed i).quietRow (t-due i) (by omega)
  rw [show due i+(t-due i)=t by omega] at v
  exact iff_of_false v (by omega)

theorem temporal (i : Nibble) (t : Nat) : atSite (install i) t 17 ↔ t=due i := by
  by_cases l : t+16<due i+100
  · have w := (observed i (t+16) l).2
    rw [Nat.add_assoc,match_bits] at w
    have k (j : Nat) (q : j<17) :
        (saved (install i) (t+(16+1))).testBit j=run (install i) (t+j) 0 := by
      simpa using retained (install i) t 17 j (by decide) q
    rw [Nat.add_right_cancel_iff] at w
    rw [←w]
    constructor
    · intro z j q
      rw [k j q]
      exact z j q
    intro z j q
    rw [←k j q]
    exact z j q
  have v := (installed i).quietSite (t-due i) (by omega)
  rw [show due i+(t-due i)=t by omega] at v
  exact iff_of_false v (by omega)

def alarm : Detector where
  start := -16
  pattern := List.ofFn (fun j : Fin 17 => Nat.testBit 13624 j.val)
  nonempty := by decide

theorem pulse (i : Nibble) (t : Nat) : alarm.fires (run (install i) t) ↔ t=due i := by
  rw [←spatial,Detector.fires]
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h j l
    have p := h ⟨16-j,by simp;omega⟩
    dsimp only at p
    rwa [show -16+↑(16-j:Nat)= -(j:Int) by omega] at p
  intro h j
  have b := j.isLt
  change j.val<17 at b
  have p := h (16-j.val) (by omega)
  rwa [show 16-(16-j.val)=j.val by omega,
    show -(↑(16-j.val:Nat):Int)= -16+j.val by omega] at p


private theorem short : ∀j : Fin 16,
    (evolve (packed 0) 286).testBit (2720-286-j.val)=Nat.testBit 13624 (16-j.val) ∧
    (evolve (packed 0) (286+j.val)).testBit (2720-(286+j.val)-0)=Nat.testBit 1022 j.val :=
  by decide +kernel

/-- Both signatures acquire a spurious match upon removing their
outermost sample. This concerns anchored consecutive prefixes. -/
theorem sharp : 286≠due 0 ∧ atRow (install 0) 286 16 ∧ atSite (install 0) 286 16 := by
  have h : due 0=1857 := by decide
  refine ⟨by omega,?_,?_⟩
  · intro j l
    rw [←frame 0 _ _ (by omega) (by omega)]
    exact (short ⟨j,l⟩).1
  intro j l
  have v := frame 0 (286+j) 0 (by omega) (by omega)
  simp only [Int.natCast_zero,Int.neg_zero] at v
  rw [←v]
  exact (short ⟨j,l⟩).2

end Rule30.TagRelay.Sixteen
