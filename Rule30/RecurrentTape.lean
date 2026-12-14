import Rule30.RecurrentNand
import Rule30.RoutingSync

/-!
Every control used here is 19 cells wide and takes 13 ticks.
Inverting one control adds at most one background period to the
finite patch on the left. Thus every finite list of commands uses
the same fixed initial left period with the same phase.
-/
namespace Rule30.Recurrent.Line
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

def Tail (x : Row) (n : Nat) := ∀ i : Int, i < -12238*(n:Int) → x i = ground i

private def marks := [13,32,40,54,57,64,74,81,98,162,175,196,207]
private def sample := ring >>> 11726

private theorem barrier : Routing.Sync.test 512 sample 0 512 marks = true := by
  decide +kernel

private theorem seen (n : Nat) :
    Has ground (-784-12238*(n:Int)) 512 sample := by
  intro i hi
  rw [sample,Nat.testBit_shiftRight,ground,if_pos (by omega),
    show (-784-12238*(n:Int)+i+272)%12238 = 11726+(i:Int) by omega]
  rw [show (11726+(i:Int)).toNat = 11726+i by omega]

theorem pull_tail {x : Row} {n : Nat} (h : Tail (Recurrent.turn x) n) :
    Tail x (n+1) := by
  let j : Int := -784-12238*(n:Int)
  intro i hi
  have lo : i < j := by unfold j; omega
  have f : Sync.Strip (Sync.slide ground marks.length) (Sync.slide ground marks.length)
      (Sync.slide x marks.length) i (j+512) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k hk
    have u := left (x:=ground) (fun _ _ => rfl) (k+19) (by unfold j at hk; omega)
    have v := h (k+19) (by unfold j at hk; omega)
    have eq := u.trans v.symm
    unfold Recurrent.turn at eq
    rw [show k+19-6=k+↑(13:Nat) by omega] at eq
    exact eq
  have e := Sync.check barrier (seen n) (by change i ≤ j+↑(0:Nat); omega) f
  exact (e.same i (by change i < j+↑(0:Nat); omega)).symm

theorem op_tail {y : Row} {n : Nat} {a u : Nat} (h : Tail y n)
    (s : (Op.mk 13 19 a u).Safe) : Tail ((Op.mk 13 19 a u).load y) (n+1) := by
  apply pull_tail
  intro i hi
  have q := (ready s y).2 i (by omega)
  rw [Op.turn] at q
  change run _ 13 (i+13-19) = _ at q
  rw [show i+13-19=i-6 by omega,h i hi] at q
  exact q

def clock : Nat → Row → Row
  | 0,y => y
  | k+1,y => command.load (clock k y)

theorem clock_tail {y : Row} {n : Nat} (h : Tail y n) (k : Nat) :
    Tail (clock k y) (n+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact op_tail ih safe

variable {x y : Row} {k : Nat} {s : Phase}

theorem normalized (x : Row) : command.turn x = Recurrent.turn x := by
  funext i
  change run x 13 (i+13-19) = run x 13 (i-6)
  rw [show i+13-19=i-6 by omega]

theorem command_word (k : Nat) (y : Row) : Pins (clock k y) (19*k) ground := by
  induction k with
  | zero => intro i lo hi; omega
  | succ k ih =>
    rw [clock,show 19*(k+1)=19+19*k by omega]
    apply recover safe (ready safe _).1 present
    intro i lo hi
    rw [(ready safe _).2 i hi, cycle i hi]
    exact ih i lo hi

theorem clock_read (h : LeftEq x (clock k y)) : LeftEq (frame x k) y := by
  induction k generalizing x with
  | zero => rwa [frame_zero]
  | succ k ih =>
    rw [clock] at h
    rw [Nat.add_comm,frame_add,show frame x 1 = command.turn x by
      rw [normalized,show (1:Nat)=0+1 by rfl,frame_step,frame_zero]]
    exact ih (readied safe h).2

structure At (x y : Row) (s : Phase) : Prop where
  base : LeftEq x y
  data : Has x 0 102 (word s)

theorem At.ready (r : At x ground s) : Ready x s := ⟨r.base,r.data⟩

private theorem cycle_ok (s : Phase) :
    elapsed (plan s) = 13 ∧ checkSteps (word (s+1)) 102 121 (tape (word s)) (plan s) = true := by
  decide +revert +kernel

theorem At.one (r : At x (command.load y) s) : At (Recurrent.turn x) y (s+1) := by
  obtain ⟨p,u⟩ := readied safe r.base
  rw [normalized] at u
  have cmd : Has x (-19) 19 280326 := p
  have e := sound (cmd.append r.data) (cycle_ok s).2
  rw [(cycle_ok s).1] at e
  refine ⟨u,?_⟩
  intro i hi
  rw [e i hi,Recurrent.turn]
  congr 1
  omega

theorem At.skip (r : At x (clock k y) s) : At (frame x k) y (advance s k) := by
  induction k generalizing x s with
  | zero => rw [frame_zero,advance_zero]; exact r
  | succ k ih =>
    rw [advance_first,Nat.add_comm,frame_add,show frame x 1 = Recurrent.turn x by
      rw [show (1:Nat)=0+1 by rfl,frame_step,frame_zero]]
    exact ih r.one

theorem load_segment {n a : Nat} {d : List Bool} (h : LeftEq x (clock k y))
    (input : Has x 0 n a) (room : 19*k ≤ 12574)
    (cert : prepared k n a s d = true) : At (frame x k) y s := by
  have prev : Has x (-19*(k:Int)) (19*k) (prior k) := by
    have f := before (x:=ground) (fun _ _ => rfl) k room
    intro i hi
    rw [h _ (by omega),command_word k y _ (by omega) (by omega),f i hi]
  rw [prepared,Bool.and_eq_true,beq_iff_eq] at cert
  have body : Has x (-19*(k:Int)+↑(19*k)) n a := by
    rw [show -19*(k:Int)+↑(19*k)=0 by omega]
    exact input
  have e := sound (prev.append body) cert.2
  rw [cert.1] at e
  refine ⟨clock_read h,?_⟩
  intro i hi
  rw [e i hi,frame]
  congr 1
  omega

end Rule30.Recurrent.Line
