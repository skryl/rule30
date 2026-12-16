import Rule30.DrumMirrorPass

/-! A period-four counter in the eastern wake of the standard Five
rotation. The ordinary packet and 201 cells to its east agree for
all four states. The counter advances every five turns. -/
namespace Rule30.DrumEast
open DrumMirror.Rail (Bounds)
open Routing.Op (LeftEq readied)
open Packet Plan.Packed Stride
open Two.Feedback.Control
open Two.Feedback.Control.Dense (safe)
open Recurrent (frame frame_add frame_zero)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def cell (c : Fin 4) : Nat :=
  match c.val with
  | 0 => 0xc7becc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449
  | 1 => 0x2d12c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449
  | 2 => 0x93ecc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449
  | _ => 0x3112c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449

def out (c : Fin 4) := c.val.testBit 0
def clock := [153202,153202,153202,153202,153202]
def plan (c : Fin 4) : Bounds :=
  match c.val with
  | 0 => [(526,"33133"),(526,"33331"),(527,"33331"),(529,"33331"),(531,"33133")]
  | 1 => [(524,"33331"),(526,"33331"),(525,"33331"),(524,"33133"),(524,"33331")]
  | 2 => [(523,"1313131"),(526,"13333"),(527,"33331"),(528,"33331"),(526,"33313")]
  | _ => [(524,"33313"),(524,"33331"),(526,"33331"),(526,"33313"),(525,"33313")]

theorem distinct : ∀ c d : Fin 4, cell c=cell d → c=d := by decide +kernel
theorem shared : ∀ c : Fin 4, Packet.agree 221 (cell c) (cell 0)=true := by decide +kernel
theorem display : ∀ c : Fin 4, Packet.agree 20 (cell c) (1097+238*4096)=true := by decide +kernel
theorem odd : ∀ c : Fin 4, out (c+1)=(!out c) := by decide +kernel
theorem protectedClock : clock.all safe=true := by decide +kernel
theorem tested : ∀ c, DrumMirror.Rail.check 524 (cell (c+1)) clock (plan c) 524 (cell c)=true := by decide +kernel

theorem progress {m u n a : Nat} {x y : Row} {qs : List Nat} {ps : Bounds}
    (h : LeftEq x (Dense.load qs y)) (d : Has x 0 n a) (safeQ : qs.all Dense.safe=true)
    (ok : DrumMirror.Rail.check m u qs ps n a=true) :
    LeftEq (frame x qs.length) y ∧ Has (frame x qs.length) 0 m u := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [DrumMirror.Rail.check,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [List.length_nil,frame_zero]
      exact ⟨h,d.replace ok.1 ok.2⟩
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons rs ps =>
      rcases rs with ⟨r,s⟩
      rw [List.all_cons,Bool.and_eq_true] at safeQ
      rw [DrumMirror.Rail.check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨p,tape⟩ := readied (Dense.shielded safeQ.1) h
      have v : Has x (-19) 19 q := p
      have g := sound (v.append d) ok.1.2
      rw [ok.1.1] at g
      have e : Has (frame x 1) 0 r (evolve (join 1 19 q a) 13) := by
        intro i l
        rw [g _ l,frame]
        congr 1
        omega
      have w : LeftEq (frame x 1) (Dense.load qs y) := by
        intro i hi
        have z := tape i hi
        change run x 13 (i+13-19)=_ at z
        rw [show i+13-19=i-6 by omega] at z
        exact z
      rw [List.length_cons,show qs.length+1=1+qs.length by omega,frame_add]
      exact ih w e safeQ.2 ok.2

def state (c : Fin 4) : Nat → Fin 4
  | 0 => c
  | n+1 => state (c+1) n

def preload (y : Row) : Nat → Row
  | 0 => y
  | n+1 => Dense.load clock (preload y n)

theorem advance {x y : Row} {c : Fin 4} (n : Nat) (h : LeftEq x (preload y n))
    (d : Has x 0 524 (cell c)) :
    LeftEq (frame x (5*n)) y ∧ Has (frame x (5*n)) 0 524 (cell (state c n)) := by
  induction n generalizing x c with
  | zero =>
    rw [Nat.mul_zero,frame_zero,state]
    exact ⟨h,d⟩
  | succ n ih =>
    rw [preload] at h
    have a := progress h d protectedClock (tested c)
    rw [show clock.length=5 by rfl] at a
    rw [Nat.mul_succ,Nat.add_comm (5*n),frame_add,state]
    exact ih a.1 a.2

theorem parity (c : Fin 4) (n : Nat) :
    out (state c n)=xor (out c) (decide (n%2=1)) := by
  induction n generalizing c with
  | zero => simp [state]
  | succ n ih =>
    rw [state,ih,odd]
    rcases (by omega : n%2=0 ∨ n%2=1) with t|t
    · simp [t,show (n+1)%2=1 by omega]
    simp [t,show (n+1)%2=0 by omega]

end Rule30.DrumEast
