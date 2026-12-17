import Rule30.BobbinLogicHeavy
import Rule30.BobbinLogicCapacityWord

/-! Uniform bounds on one pass of a live track controller. For v
framed symbols the pass costs at most Dv eight-rule commands. Its
next framed length is at least 2v and at most twice the number of
letters in the phase-four part of the pass. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

private theorem baseCost (h r : Nat) :
    Timing.base (h+2) (2^h*(4*r+1))≤40*(2^h*(4*r+1)) := by
  induction h with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,Timing.base,Timing.base,Timing.base]
    omega
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc,Timing.base,
      show (2*(2^h*(4*r+1))+1)/2=2^h*(4*r+1) by omega]
    omega

theorem duration (P w : Word) (h : Nat) (l : w.length%2^(h+2)=2^h) :
    Timing.commands P w h≤(40+8*P.length)*w.length := by
  have e : w.length=2^h*(4*(w.length/2^(h+2))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters h).1,←l,Nat.div_add_mod]
  have b := baseCost h (w.length/2^(h+2))
  rw [←e] at b
  have q : (pick (2^(h+1)) 0 w).length≤w.length := by
    apply Nat.le_of_not_gt
    intro tooMany
    have g := (pick_index (Nat.two_pow_pos _) 0 w w.length).mp tooMany
    exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) g
  rw [Timing.commands,Nat.add_mul]
  exact Nat.add_le_add b (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    (Nat.le_trans (List.length_filter_le ..) q))

variable {α : Type} (a : Alphabet α) (c : Controller α)

def speed := (40+8*(a.program c).length)*(a.size c+20*a.B)

theorem speed_pos : 0<speed a c :=
  Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le (a.size_pos c) (Nat.le_add_right _ _))

private theorem dominates {v : List (Sym α)} {u : Word}
    (e : (a.raw c v).length≤weight (a.program c) u) : v.length≤2*u.length := by
  have l := Nat.le_trans e (cheap _ _)
  rw [Alphabet.raw,Alphabet.tape_length,Alphabet.program_length] at l
  have f := a.size_pos c
  have g := Nat.mul_le_mul_left u.length (show a.size c+1≤2*a.size c by omega)
  rw [Nat.mul_left_comm u.length 2,←Nat.mul_assoc] at g
  apply Nat.le_of_not_gt
  intro big
  have r := Nat.mul_lt_mul_of_pos_right big f
  omega

theorem pass {l : Lane} {v t : List (Sym α)} {z : List α}
    (r : Trace c (a.extra c) l v t) (e : l=entry c z)
    (g : kind c z≠.halt) (nonempty : 0<v.length) :
    ∃d i u,d≤speed a c*v.length ∧
      iterateSource CTS.next (a.loaded c v) d=a.loaded c t ∧
      iterateSource CTS.next (a.loaded c v) i=state (a.program c) u [] ∧
      i+8*u.length≤d ∧ 7*u.length<2*weight (a.program c) u ∧
      v.length*2≤t.length ∧ t.length≤2*u.length := by
  subst l
  obtain ⟨k,m,z'⟩ := entry_case a c z
  have f := a.end_offset c r
  rw [m,z'] at f
  have y : Select (a.program c) (a.raw c v) k=a.raw c t := by
    have j := a.scan_live c r ((entry_live c _).mpr g)
    rw [Alphabet.scan,m,z'] at j
    rw [Select,j,Alphabet.raw,Alphabet.restore]
  have p : 0<(a.program c).length := by rw [a.program_length c];exact a.size_pos c
  obtain ⟨i,u,go,len,large,bound⟩ := final (a.program c) _ _ p (finish_mod f)
  rw [y] at large
  have growth := (a.growth c r).1
  have amount := mass a c growth
  refine ⟨Timing.commands (a.program c) (a.raw c v) k,i,u,?_,?_,go,bound,
    by omega,growth,dominates a c large⟩
  · have b := a.tape_length_le c (a.program c) v
    rw [Alphabet.program_length,Nat.mul_comm v.length] at b
    rw [speed,Nat.mul_assoc]
    exact Nat.le_trans (duration _ _ _ (finish_mod f)) (Nat.mul_le_mul_left _ b)
  have n := Timing.reached _ _ _ p (finish_mod f)
  rw [y] at n
  exact n

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
