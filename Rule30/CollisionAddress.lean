import Rule30.CollisionChain

/-!
A moving marker reads an unbounded address at a fixed station. Its
launch site is determined by the switch tape. The marker traverses
ordinary register tiles while the station stays at the same physical
sites. Its first appearance there reads the selected memory word.
-/
namespace Rule30.Collision.Address
open Packet Plan.Packed Ruler
open Chain (Tape Pair on quietTape block seam bound)

private def guard : Nat := 0xfc710fc710fc710
private def waiting (p : Pair) := join 1 60 guard (block p)
private def active (p : Pair) := join 1 60 guard (join 1 156 (block p) 0x8710)

variable {x : Row} {j : Int} {w : List Pair} {p : Pair}

private theorem last (h : Tape x j w) : Has x (j-60) 60 guard := by
  cases w with
  | nil =>
    intro i hi
    rw [h _ (by omega),background,show ((j-60+↑i-j)%20).toNat=i%20 by omega]
    exact (show ∀ i : Fin 60, guard.testBit i.val =
      (Weighted.code Weighted.pad).testBit (i.val%20) by decide +kernel) ⟨i,hi⟩
  | cons p w =>
    intro i hi
    have eq : ∀ p, ∀ i : Fin 60, guard.testBit i.val = (block p).testBit (96+i.val) :=
      by intro p;rcases p with ⟨a,b⟩;decide +revert +kernel
    rw [eq p ⟨i,hi⟩,h.1 _ (by dsimp;omega)]
    congr 1;dsimp;omega

private theorem packet (h : Tape x j (p::w)) : Has x (j-216) 216 (waiting p) := by
  have a := last h.2
  rw [show j-156-60=j-216 by omega] at a
  exact a.append (m:=156) (b:=block p) (by rw [show j-216+↑(60:Nat)=j-156 by omega];exact h.1)

private theorem train (h : Tape x j (p::w)) (started : alarm x j) : Has x (j-216) 232 (active p) := by
  have a := last h.2
  rw [show j-156-60=j-216 by omega] at a
  have b := h.1.append (m:=16) (b:=0x8710) (by rw [show j-156+↑(156:Nat)=j by omega];exact started)
  exact a.append (m:=172) (b:=join 1 156 (block p) 0x8710)
    (by rw [show j-216+↑(60:Nat)=j-156 by omega];exact b)

private theorem exclude {z n a t : Nat} {y : Row} {b q : Int}
    (h : Has y b n a) (fit : z+16+2*t ≤ n) (whereAt : b+t+↑z=q)
    (neg : agree 16 (evolve a t >>> z) 0x8710 = false) :
    ¬ alarm (run y t) q := by
  intro hit
  have data := h.after (m:=z+16) t fit
  have eq : agree 16 (evolve a t >>> z) 0x8710 = true := by
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,ones_bit]
    by_cases small : k < 16
    · rw [hit k small,data _ (by omega),show b+↑t+↑(z+k)=q+↑k by omega]
    simp [small]
  exact Bool.false_ne_true (neg.symm.trans eq)

set_option maxHeartbeats 12000000 in
private theorem quiet_check : ∀ p : Pair, on p = false → ∀ t : Fin 12, ∀ z : Fin 201,
    z.val+16+2*t.val ≤ 216 →
    agree 16 (evolve (waiting p) t.val >>> z.val) 0x8710 = false := by
  intro p;rcases p with ⟨a,b⟩;decide +revert +kernel

private theorem translate (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (fun k => x (j+k)) t i = run x t (j+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    congr 1 <;> congr 1 <;> omega

private theorem initial_quiet (h : Tape x j w) (off : quietTape w) (t : Nat)
    (r : t < 12) (s : Int) (far : s+15+t<j) : ¬ alarm (run x t) s := by
  induction w generalizing j with
  | nil =>
    intro hit
    apply Collision.silent false false rfl t (s-j)
    intro i hi
    rw [hit i hi,show s+↑i=j+(s-j+↑i) by omega,← translate]
    refine light_cone (fun k _ hk => ?_)
    rw [h _ (by omega),show j+k-j=k by omega,(tails _ _ _).1 (by omega)]
  | cons p w ih =>
    by_cases low : s-t < j-216
    · exact ih h.2 (fun _ a => off _ (List.mem_cons_of_mem _ a)) (by omega)
    let z := (s-t-(j-216)).toNat
    exact exclude (packet h) (z:=z) (by unfold z;omega) (by unfold z;omega)
      (quiet_check p (off p (by simp)) ⟨t,r⟩ ⟨z,by unfold z;omega⟩
        (by dsimp;unfold z;omega))

/-- A quiet tape cannot fire in the part of spacetime whose entire cone
lies in the tape. The continuation to its right is arbitrary. -/
theorem clean (h : Tape x j w) (off : quietTape w) (t : Nat)
    (s : Int) (far : s+15+t<j) : ¬ alarm (run x t) s := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    by_cases small : t < 12
    · exact initial_quiet h off t small s far
    intro hit
    apply ih (t-12) (by omega) (s-12) (by omega)
    intro i hi
    rw [hit i hi,show t=12+(t-12) by omega,run_add]
    have eq : run (run x 12) (t-12) (s+↑i) =
        run (fun k => x (-12+k)) (t-12) (s+↑i) := by
      refine light_cone (fun k _ hk => ?_)
      have e := h.steady off (-12+k) (by omega)
      unfold frame at e
      rwa [show (-12:Int)+k+↑(12:Nat)=k by omega] at e
    rw [eq,translate]
    congr 1 <;> omega

private def watch (p : Pair) (d t : Nat) :=
  let z := 216-60*d-t
  let phase := Weighted.chunk 232 (active p) (t/3)
  decide (z+16+2*(t%3) ≤ phase.1) &&
    !(agree 16 (evolve phase.2 (t%3) >>> z) 0x8710)

set_option maxHeartbeats 12000000 in
private theorem check : ∀ p : Pair, on p = false → ∀ d : Fin 2, ∀ t : Fin 96,
    watch p (d.val+1) t.val = true := by
  intro p;rcases p with ⟨a,b⟩;decide +revert +kernel

private theorem between (h : Tape x j (p::w)) (off : quietTape (p::w)) (go : alarm x j)
    (d t : Nat) (pos : 0<d) (lt : t<96) :
    ¬ alarm (run x t) (j-60*(d:Int)) := by
  by_cases far : 3 ≤ d
  · exact clean h off t _ (by omega)
  have ok := check p (off p (by simp)) ⟨d-1,by omega⟩ ⟨t,lt⟩
  simp only [watch,show d-1+1=d by omega,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  have known := Weighted.chunk_sound (train h go) (t/3) (by have := ok.1;omega)
  have e := exclude known (t:=t%3) (z:=216-60*d-t) (q:=j-60*(d:Int))
    ok.1 (by omega) ok.2
  rw [← run_add,show 3*(t/3)+t%3=t by omega] at e
  exact e

private theorem crossed {target n a t : Nat} (h : Tape x j w) (off : quietTape w)
    (last : Has x (j-24) 24 seam) (input : Has x (j-24) n a)
    (ok : Weighted.verify seam target n a t = true) :
    Tape (run x (12*t)) (j+↑(12*t)) w ∧
    Has (run x (12*t)) (j+↑(12*t)) 16 target := by
  induction t generalizing x j n a with
  | zero =>
    simp only [Weighted.verify,Weighted.verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have reg := (Has.split (n:=24) (m:=16) (input.replace ok.1 ok.2)).2
    simpa [run] using And.intro h reg
  | succ t ih =>
    simp only [Weighted.verify,Weighted.verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have mid := Weighted.chunk_sound input 4 (by have := ok.1.1; omega)
    rw [show 3*4 = 12 by decide, show j-24+↑(12:Nat) = j+12-24 by omega] at mid
    have same := mid.replace ok.1.1 ok.1.2
    have moved : Tape (run x 12) (j+12) w := by
      apply h.shift 12
      intro i hi
      by_cases far : i < j-24
      · exact h.steady off i far
      have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rwa [show j+12-24+↑(i-(j-24)).toNat = i+12 by omega,
        show j-24+↑(i-(j-24)).toNat = i by omega] at eq
    rw [Nat.mul_succ, show 12*t+12 = 12+12*t by omega,run_add,Int.natCast_add,← Int.add_assoc]
    exact ih moved same mid ok.2


theorem step (h : Tape x j (p::w)) (off : quietTape (p::w)) (go : alarm x j) :
    Tape (run x 96) (j-60) w ∧ alarm (run x 96) (j-60) := by
  have q := off p (by simp)
  have r : quietTape w := fun p hp => off p (List.mem_cons_of_mem _ hp)
  have combo := h.1.append (m:=16) (b:=0x8710)
    (by rw [show j-156+↑(156:Nat)=j by omega];exact go)
  have entry := h.2.last.append (m:=156+16) (b:=join 1 156 (block p) 0x8710)
    (by rw [show j-156-24+↑(24:Nat)=j-156 by omega];exact combo)
  rw [show j-60=j-156+↑(12*8:Nat) by omega]
  exact crossed (target:=0x8710) (t:=8) h.2 r h.2.last entry (Chain.transfers p q)

/-- First occurrence at a fixed location. -/
def FirstAt (x : Row) (j : Int) (t : Nat) :=
  alarm (run x t) j ∧ ∀ s < t, ¬ alarm (run x s) j

theorem transit (h : Tape x j w) (off : quietTape w) (go : alarm x j)
    (n : Nat) (lt : n ≤ w.length) :
    Tape (run x (96*n)) (j-60*(n:Int)) (w.drop n) ∧
      FirstAt x (j-60*(n:Int)) (96*n) := by
  induction n generalizing x j w with
  | zero =>
    simp only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,run,List.drop_zero]
    exact ⟨h,go,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | succ n ih =>
    cases w with
    | nil => simp at lt
    | cons p w =>
      obtain ⟨after,marker⟩ := step h off go
      obtain ⟨a,b,c⟩ := ih after (fun q hq => off q (List.mem_cons_of_mem _ hq)) marker (by simpa using lt)
      rw [show 96*(n+1)=96+96*n by omega,show j-60*↑(n+1)=j-60-60*↑n by omega,
        List.drop_succ_cons,run_add]
      refine ⟨a,by rw [run_add];exact b,?_⟩
      intro t ht
      by_cases early : t<96
      · rw [show j-60-60*↑n=j-60*↑(n+1) by omega]
        exact between h off go (n+1) t (by omega) early
      rw [show t=96+(t-96) by omega,run_add]
      exact c (t-96) (by omega)

private theorem first_launch (h : Tape x j w) (off : quietTape w)
    (hot : on p = true) (a : Has x j 156 (block p)) (n t : Nat) (ht : t < 12) :
    ¬ alarm (run x t) (j+12-60*(n:Int)) := by
  cases n with
  | zero =>
    have eq : p=(true,true) := by
      rcases p with ⟨a,b⟩;simp [on] at hot;rw [hot.1,hot.2]
    subst p
    have check : ∀ t : Fin 12,
        agree 16 (evolve (block (true,true)) t.val >>> (12-t.val)) 0x8710 = false := by
      decide +kernel
    exact exclude a (z:=12-t) (by omega) (by omega) (check ⟨t,ht⟩)
  | succ n => exact clean h off _ _ (by omega)

theorem read_tape (h : Tape x j w) (off : quietTape w)
    (hot : on p = true) (a : Has x j 156 (block p)) (n : Nat) (lt : n ≤ w.length) :
    Tape (run x (12+96*n)) (j+12-60*(n:Int)) (w.drop n) ∧
      FirstAt x (j+12-60*(n:Int)) (12+96*n) := by
  obtain ⟨next,marker⟩ := Chain.activate h off hot a
  obtain ⟨r,b,c⟩ := transit next off marker n lt
  rw [run_add]
  refine ⟨r,by rw [run_add];exact b,?_⟩
  intro s hs
  by_cases small : s<12
  · exact first_launch h off hot a n s small
  rw [show s=12+(s-12) by omega,run_add]
  exact c _ (by omega)

end Rule30.Collision.Address
