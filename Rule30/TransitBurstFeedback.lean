import Rule30.TransitBurstReuse

/-!
The remaining 126 ticks carry every possible four-bit write to the
next gate. A diagnostic change to Q at the time of its write affects
that gate without changing D, E or V at its input. The exact finite
clock and the four-cell pulse test also recognize all active operations.
-/
namespace Rule30.Transit.Burst
open Ruler (frame same)
open HeadContact (Reaches Train probe write)

namespace Port.Live
variable {p : Port} {x : Row} (h : p.Live x)
include h

private theorem above {r : Port} {y : Row} (a : r.Live y) (b : p.s=r.s) :
    ∀ j≥4, x j=y j := by
  intro j u
  have c : p.word >>> 4=r.word >>> 4 := by rw [header,header,b]
  have z := congrArg (fun w : Nat => w.testBit (j-4).toNat) c
  simp only [Nat.testBit_shiftRight] at z
  rw [h _ (by omega),a _ (by omega),show (j+↑(0:Nat)).toNat=4+(j-4).toNat by omega,z]

/-- Complete recovery from arbitrary raw writes at the two-tick boundary. -/
theorem resume (y : Row) (e : ∀ j≥4, y j=frame x 2 j) :
    (data y (!p.s)).Live (frame y 126) := by
  let v := data y (!p.s)
  let r := v.after 7
  have b : r.step=v := v.period
  have u : p.s=r.s := by
    have a := congrArg Port.s b
    change (!r.s)= !p.s at a
    exact (Bool.not_inj a).symm
  let z := clip 0 r.word
  have q : r.Live z := start _ _
  have w := q.result
  rw [b] at w
  have g : ∀ j≥(0:Int), y j=frame z 2 j := by
    intro j l
    by_cases k : j≥4
    · exact (e _ k).trans (same (h.above q u) 2 _ k)
    have t : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases t with rfl|rfl|rfl|rfl
    · exact (congrArg Port.v w).symm
    · exact (congrArg Port.q w).symm
    · exact (congrArg Port.e w).symm
    exact (congrArg Port.d w).symm
  have a := same g 126
  rw [← Ruler.add,show 2+126=128 by decide] at a
  have f := (retained r z q).2.2.2
  rw [b] at f
  exact fun j l => (a _ (by omega)).trans (f _ l)

/-- Intervention at the write, two ticks into the previous operation.
If D is high at the next gate this reverses the V result there. -/
theorem diagnostic_q (a : p.step.d=true) :
    let y := frame (invert (frame x 2) 1) 126
    read y={p.step with q:= !p.step.q} ∧
      frame y 2 0= !frame x (128+2) 0 := by
  let w := invert (frame x 2) 1
  have e : ∀ j≥4, w j=frame x 2 j := fun j l => if_neg (by omega)
  have g := h.resume w e
  have f : data w (!p.s)={p.step with q:= !p.step.q} := by
    rw [← h.result]
    simp [data,w,invert]
  rw [f] at g
  refine ⟨g.observed,?_⟩
  rw [Ruler.add,g.bit,(retained p x h).2.2.2.bit]
  simp only [command,a,Bool.true_and]
  cases p.step.e <;> cases p.step.q <;> cases p.step.v <;> decide

end Port.Live

def Launch (x : Row) :=
  let s := route x
  Mark x ∧ x s=true ∧ x (s-1)=false ∧ x (s-2)=false ∧ x (s-3)=false

instance (x : Row) : Decidable (Launch x) := by unfold Launch;infer_instance

theorem launch_test (x : Row) : Launch x ↔ Mark x ∧ Pulse x (route x) 4 := by
  let s := route x
  refine and_congr_right fun _ => and_congr_right fun a => ?_
  rw [HeadContact.reaches_iff a]
  constructor
  · rintro ⟨d,e,f⟩ j l r
    have k : j=s-1 ∨ j=s-2 ∨ j=s-3 := by unfold s;omega
    rcases k with rfl|rfl|rfl <;> assumption
  exact fun d => ⟨d _ (by omega) (by omega),d _ (by omega) (by omega),
    d _ (by omega) (by omega)⟩

theorem State.launch_test (x : State) (t : Nat) :
    Launch (frame x.seed t) ↔ ∃ n, t=128*n ∧ (x.iter n).p.carry=true := by
  rw [Burst.launch_test,x.clock]
  constructor
  · rintro ⟨⟨n,rfl⟩,a⟩
    rw [x.trajectory] at a
    exact ⟨n,rfl,(x.iter n).prepare.local_test.mp a⟩
  rintro ⟨n,rfl,a⟩
  rw [x.trajectory]
  exact ⟨Nat.dvd_mul_right _ _,(x.iter n).prepare.local_test.mpr a⟩

/-- First subsequent visit over all gate times, including the gate
times on which no pulse enters high memory. -/
theorem State.next_visit (x : State) (a : x.p.carry=true) {i : Nat}
    (g : Reaches x.seed x.p.head (x.p.engine.distance i)) :
    let k := x.p.engine.distance i
    let t := 1024*2^i
    Launch (frame x.seed t) ∧
    Pulse (frame x.seed t) x.p.head k ∧
    probe (frame x.seed t) x.p.head k=write x.seed x.p.head k ∧
    ∀ n, 0<n → n<t → Mark (frame x.seed n) → ¬Pulse (frame x.seed n) x.p.head k := by
  have u := (x.carried_access a g).2.2
  have reset (n : Nat) : Pulse (frame x.seed (1024*n)) x.p.head 4 ∧
      Pulse (frame x.seed (1024*n)) (route (frame x.seed (1024*n))) 4 := by
    rw [x.laps]
    have v := (State.mk x.p (x.high+n)).prepare
    exact ⟨v.fixed.mpr a,v.local_test.mpr a⟩
  have r := reset (2^i)
  have w : Reaches (frame x.seed (1024*2^i)) x.p.head (x.p.engine.distance i) := by
    rw [x.carried a,← Port.front] at g ⊢
    have z := (x.p.engine.reuse (n:=x.high+1) (i:=i) g).1
    rw [Train.phase_add _ (x.high+1),Port.cycleLength] at z
    exact z
  refine ⟨(Burst.launch_test _).mpr ⟨(x.clock _).mpr
    (Nat.dvd_trans (by decide : 128 ∣ 1024) (Nat.dvd_mul_right _ _)),r.2⟩,
    ⟨r.1.1,w⟩,u.1,?_⟩
  intro n l d m y
  obtain ⟨b,rfl⟩ := (x.clock n).mp m
  have j : 128*b=1024*(b/8)+128*(b%8) := by omega
  by_cases e : b%8=0
  · rw [j,e,Nat.mul_zero,Nat.add_zero] at y
    exact u.2 (b/8) (by omega) (by omega) y.2
  have q : Pulse (frame x.seed (128*b)) x.p.head 4 :=
    ⟨y.1,fun z h l => y.2 _ h (Nat.lt_of_lt_of_le l (x.p.next_address i))⟩
  rw [j,Ruler.add,x.laps] at q
  exact (State.mk x.p (x.high+b/8)).prepare.separated a _ (by omega : 0<b%8) (by omega) q

end Rule30.Transit.Burst
