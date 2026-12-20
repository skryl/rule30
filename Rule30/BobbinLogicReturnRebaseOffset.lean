import Rule30.ForwardLoomBobbinAction
import Rule30.ForwardLoomBobbinSuffix

/-! Two necessary, independently timed returns for a population update
5n ↦ m*n+d, with m and d positive. The empty population fixes the
entire normalized unit up to its width and charge. No fixed internal
phase trace or neutral-bulk assumption is used. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Offset
open Action (rep)
set_option Elab.async false

def strips (s : Digit) : Tape → Nat → Tape
  | _,0 => []
  | w,n+1 => w ++ strips s (Suffix.rotate s w) n

def exit (s : Digit) (q : Digit) : Nat → Digit
  | 0 => q
  | n+1 => exit s (q+s) n

def latent (q : Digit) (v : Tape) (s : Digit) (w : Tape) (n : Nat) : State :=
  ⟨exit s q n,v ++ strips s w n⟩

def row (p : Digit) (c a : Tape) (n : Nat) := turn ⟨p,c ++ rep a n⟩

theorem mass (s : Digit) (w : Tape) (n : Nat) :
    (strips s w n).length=n*w.length := by
  induction n generalizing w with
  | zero => simp [strips]
  | succ n ih =>
    rw [strips,List.length_append,ih,Suffix.rotate,List.length_map,Nat.succ_mul,Nat.add_comm]

theorem head (s : Digit) (w : Tape) (n : Nat) (a : 0<n) :
    (strips s w n).take w.length=w := by
  cases n with
  | zero => contradiction
  | succ n => rw [strips,List.take_left]

theorem expand (q : Digit) (a : Tape) (n : Nat) :
    send q (rep a n) =
      ⟨exit (send 0 a).write q n, strips (send 0 a).write (send q a).ones n⟩ := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [rep,send.append,Action.translate,ih,exit,strips]
    have t : (send (q+(send 0 a).write) a).ones=Suffix.rotate (send 0 a).write (send q a).ones := by
      rw [show q+(send 0 a).write=(send 0 a).write+q by
        exact (show ∀x y : Digit,x+y=y+x by decide) _ _,Suffix.translate]
    rw [t];rfl

theorem profile (p : Digit) (c a : Tape) (n : Nat) :
    row p c a n=latent (send p c).write (send p c).ones (send 0 a).write
      (send (send p c).write a).ones n := by
  change send p (c ++ rep a n)=_
  rw [send.append,expand]
  rfl

def Updates (p : Digit) (c a : Tape) (m d budget : Nat) :=
  ∀n,∃t,0<t ∧ t≤budget ∧ turns (row p c a (5*n)) t=row p c a (d+m*n)

/-- The terms v, q, s and w parameterize the finite search. In
particular a search over v needs no bound on either raw input word. -/
structure Test (v : Tape) (q s : Digit) (w : Tape) (m d budget : Nat) : Prop where
  charge : s≠0
  productive : 0<w.length
  zero : ∃i,0<i ∧ i≤budget ∧ turns ⟨q,v⟩ i=latent q v s w d
  one : ∃j,0<j ∧ j≤budget ∧ turns (latent q v s w 5) j=latent q v s w (d+m)

theorem required {p : Digit} {c a : Tape} {m d budget : Nat}
    (charged : (send 0 a).write≠0) (productive : 0<(send 0 a).ones.length)
    (h : Updates p c a m d budget) :
    Test (send p c).ones (send p c).write (send 0 a).write
      (send (send p c).write a).ones m d budget := by
  have a0 := h 0
  have a1 := h 1
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,profile] at a0 a1
  refine ⟨charged,?_,?_,a1⟩
  · rw [Suffix.extent];exact productive
  · simpa only [latent,exit,strips,List.append_nil] using a0

variable {q s : Digit} {v w : Tape} {m d budget : Nat}

theorem extract (h : Test v q s w m d budget) (a : 0<d) :
    ∃i,0<i ∧ i≤budget ∧
      let z := turns ⟨q,v⟩ i
      z.write=exit s q d ∧ z.ones.take v.length=v ∧
        z.ones.length-v.length=d*w.length ∧
        (z.ones.drop v.length).take w.length=w := by
  obtain ⟨i,l0,t,b⟩ := h.zero
  refine ⟨i,l0,t,?_⟩
  dsimp only
  rw [b,latent,List.take_left,List.drop_left,List.length_append,mass,Nat.add_sub_cancel_left,head s w d a]
  simp

theorem checkNext (h : Test v q s w m d budget) (a : 0<m) :
    ∃i,0<i ∧ i≤budget ∧
      let z := turns (latent q v s w 5) i
      z.write=exit s q (d+m) ∧ z.ones.take v.length=v ∧
        z.ones.length-v.length=(d+m)*w.length ∧
        d*w.length<z.ones.length-v.length ∧ z.ones.drop v.length=strips s w (d+m) := by
  obtain ⟨i,l0,t,b⟩ := h.one
  refine ⟨i,l0,t,?_⟩
  dsimp only
  rw [b,latent,List.take_left,List.drop_left,List.length_append,mass,Nat.add_sub_cancel_left]
  have l := Nat.mul_pos a h.productive
  simp [Nat.add_mul,l]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Offset
