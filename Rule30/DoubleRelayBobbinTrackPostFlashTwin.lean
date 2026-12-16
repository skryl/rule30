import Rule30.CompassQueueFlareCut
import Rule30.CompassQueueFlarePortReady

/-! A single incoming bit, with twelve fixed lower sites and an
unrestricted eastern continuation, supplies one of two equally fast
wave profiles. Each remains readable arbitrarily far west. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center.Masks (word_next)
set_option Elab.async false

def Ready (x : Row) (a : Int) := Base x a 47 ∧ word x a 12=376

variable {x : Row} {a : Int} {n t : Nat}

theorem Ready.armed (h : Ready x a) : Armed x a := by
  refine ⟨h.1,?_⟩
  rw [←Port.shrink x a 12 4 (by decide),h.2]

theorem Ready.packed (h : Ready x a) :
    word x a 13=376+4096*(x (a+12)).toNat := by
  have m := crop x a 12
  rw [h.2] at m
  have q := short x a 13
  have z := Center.word_bit x a (show 12<13 by decide)
  change (word x a 13).testBit 12=x (a+12) at z
  rw [←z]
  change word x a 13%4096=376 at m
  change word x a 13<8192 at q
  rcases (show word x a 13=376 ∨ word x a 13=4472 by omega) with r|r <;> rw [r] <;> decide

/-- Admissible thirteen-bit prefixes under both choices of external
bit at each tick. The list starts at the guard and ends 37 ticks later. -/
private def list (b : Bool) (t : Nat) : List Nat :=
  (if b then [
    [4472],
    [6924],
    [2454],
    [3826, 7922],
    [543, 4639],
    [1825, 5921, 7969],
    [498, 2546, 4594, 6642],
    [543, 3615, 4639, 6687, 7711],
    [801, 1825, 2849, 4897, 5921, 7969],
    [498, 1522, 2546, 4594, 5618, 6642, 7666],
    [543, 1055, 3103, 3615, 4639, 5151, 6687, 7199, 7711],
    [800, 1568, 1824, 2848, 3616, 4896, 5664, 5920, 7712, 7968],
    [496, 880, 1520, 2544, 2928, 4592, 4976, 5616, 6640, 7024, 7664],
    [1073, 2097, 2609, 4657, 5169, 6193, 6705, 7217],
    [1626, 2906, 3162, 3674, 5722, 7002, 7258, 7770, 8026],
    [662, 1942, 3478, 4758, 6038],
    [1266, 1778, 2290, 4338, 5362, 5874, 6386, 7922],
    [1084, 3644, 4668, 5180, 6716, 7740],
    [839, 2887, 3655, 4935, 5703, 7751, 8007],
    [721, 2001, 2769, 4817, 6865],
    [1626, 2138, 2650, 5722, 6234, 6746, 7770],
    [1942, 6038, 6550],
    [2290, 3826, 4338, 6386],
    [1086, 4670, 6718],
    [2882, 3650, 7746, 8002],
    [717, 1997, 4813],
    [1653, 2165, 5749, 6261, 7797],
    [1832, 5928, 6440],
    [2540, 4076, 4588, 6636],
    [79, 5199, 7247],
    [241, 1777, 4337, 5873],
    [564, 1076, 4660, 5172],
    [1878, 3670, 5718, 5974, 7766, 8022],
    [679, 1959, 4775],
    [1720, 2232, 5816, 6328, 7864],
    [1305, 5401, 6937],
    [2479, 3503, 5551, 7599],
    [2368, 7488]]
  else [
    [376],
    [780, 4876],
    [1430, 5526, 7574],
    [1266, 3314, 5362, 7410],
    [1823, 3871, 5919, 7967],
    [417, 2465, 4513, 6561],
    [690, 3762, 4786, 6834, 7858],
    [671, 1695, 2719, 4767, 5791, 7839],
    [737, 1761, 2785, 4833, 5857, 6881, 7905],
    [562, 1586, 2610, 4658, 5682, 6706, 7730],
    [863, 1887, 2911, 4959, 5983, 7007, 8031],
    [320, 1344, 2368, 4416, 5440, 6464, 7488],
    [864, 1376, 3424, 3936, 4960, 5472, 7008, 7520, 8032],
    [609, 2657, 4705, 6753],
    [1970, 2994, 6066, 7090, 8114],
    [318, 4414],
    [962, 5058, 7106],
    [2252, 4300, 6348],
    [3447, 6519, 7543],
    [2593, 7713],
    [882, 2930, 7026],
    [2622, 4670],
    [2882, 6978, 8002],
    [718, 4814],
    [1650, 5746, 7794],
    [1853, 5949],
    [2501, 4549, 6597],
    [5336, 7384],
    [1868, 5964],
    [751, 4847],
    [1569, 5665, 7713],
    [1764, 5860],
    [2622, 4670, 6718],
    [5767, 7815],
    [712, 4808],
    [3321, 7417],
    [1807, 5903],
    [800, 4896]]).getD t []

private def shift (t : Nat) := (t-11)/2
private def pos (a : Int) (t : Nat) := a-↑(shift t)
private def phaseAt (t : Nat) : Int := 47+39*↑t-↑(shift t)
private def move (t : Nat) := decide ((t-11)%2=1)

private def valid (b : Bool) (t : Nat) : Bool :=
  (list b t).all fun w => [w,w+8192].all fun v =>
    decide (move t=true ∨ bit (phaseAt t-1)=true ∨ v.testBit 0=bit (phaseAt t)) &&
    decide (pass 13 (phaseAt t) (move t) v ∈ list b (t+1))

set_option maxHeartbeats 3000000 in
private theorem table : ∀ b : Bool,∀ t : Fin 37,valid b t.val=true := by decide +kernel

private def Good (x : Row) (a : Int) (b : Bool) (t : Nat) :=
  Base x (pos a t) (phaseAt t) ∧ word x (pos a t) 13 ∈ list b t

private theorem next {b : Bool} (h : Good x a b t) (l : t<37) :
    Good (Rule30.step x) a b (t+1) := by
  let j := pos a t
  let p := phaseAt t
  have s : word x j 14 ∈ [word x j 13,word x j 13+8192] := by
    have u : word x j 14%8192=word x j 13 := crop ..
    have r : word x j 14<16384 := short ..
    simp
    omega
  have z := table b ⟨t,l⟩
  rw [valid,List.all_eq_true] at z
  have q := List.all_eq_true.mp (z _ h.2) _ s
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at q
  have v : pos a (t+1)=j-back (move t) ∧ phaseAt (t+1)=p+39-back (move t) := by
    unfold j p pos phaseAt shift back move
    split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> constructor <;> omega
  rw [Good,v.1,v.2]
  constructor
  · apply h.1.next
    rw [Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at q
    exact q.1
  have c : x (j-1)=bit (p-1) := by rw [h.1 _ (by unfold j; omega),show phaseAt t+(j-1-pos a t)=p-1 by unfold j p; omega]
  have f : x (j-2)=bit (p-2) := by rw [h.1 _ (by unfold j; omega),show phaseAt t+(j-2-pos a t)=p-2 by unfold j p; omega]
  have g : pass 13 p (move t) (word x j 14) ∈ list b (t+1) := q.2
  cases d : move t
  · have r := word_next x (j-1) 13
    rw [Int.sub_add_cancel,c] at r
    rw [back,if_neg (by decide),Int.sub_zero,r]
    rw [d] at g
    exact g
  have r := word_next x (j-2) 13
  rw [show j-2+1=j-1 by omega,
    show word x (j-1) (13+1)=(x (j-1)).toNat+2*word x (j-1+1) 13 from rfl,
    f,c,Int.sub_add_cancel] at r
  rw [back,if_pos rfl,r]
  rw [d,pass,if_pos rfl,show 14=13+1 from rfl,crop] at g
  exact g

private theorem stage (h : Ready x a) (t : Nat) (l : t≤37) :
    Good (run x t) a (x (a+12)) t := by
  induction t with
  | zero =>
    rw [run,Good,show pos a 0=a by simp [pos,shift]]
    refine ⟨h.1,?_⟩
    rw [h.packed]
    cases x (a+12) <;> decide +kernel
  | succ t ih => exact next (ih (by omega)) (by omega)

theorem Ready.onset (h : Ready x a) :
    onset x a 1 := by
  constructor
  · have g := (stage h 11 (by decide)).2
    rw [show pos a 11=a by simp [pos,shift]] at g
    have v : ∀ b : Bool,(list b 11).all (fun w => decide (w%16≠8))=true := by decide +kernel
    change word (run x 11) a 4≠8
    rw [←Port.shrink _ _ 13 4 (by decide)]
    exact of_decide_eq_true (List.all_eq_true.mp (v _) _ g)
  intro j l c
  rw [show j=0 by omega] at c
  exact c h.armed.2

theorem Ready.first (h : Ready x (site n)) :
    first x (29+26*n) := by
  rw [show 29+26*n=11*1+flightTime n by unfold flightTime; omega]
  exact h.armed.report h.onset

theorem Ready.emit (h : Ready x a) :
    Cut.PulseAt (run x 37) (a-13) (!x (a+12)) := by
  have g := stage h 37 (by decide)
  rw [Good,show pos a 37=a-13 by unfold pos shift; omega] at g
  refine ⟨g.1.phase (by decide),?_⟩
  rw [←Port.shrink _ _ 13 10 (by decide)]
  have v : ∀ b : Bool,(list b 37).all (fun w => decide (w%1024=Cut.profile (!b)))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (v _) _ g.2)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin
