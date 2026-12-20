import Rule30.LampStopQuintDigit

/-! One twelve-tick decrement, with the full continuation exposed. -/
namespace Rule30.LampStop.Quint.Digit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

private theorem add15 (p : Trace) (d : Nat) : past p (d+15)=past p d++p := by
  unfold Twin.past part
  rw [show (d+15)%15=d%15 by omega, show (d+15)/15=d/15+1 by omega,append_train]
  simp [Twin.train,List.append_assoc]

/-- Move the origin forward while rotating the idle clock back to its home phase. -/
structure Rotation (q : Trace) (t : Nat) (a : Trace) : Prop where
  len : a.length=t
  first : a.take 4=pulse.take 4
  recent : 4≤t
  closed : a ++ q=pulse ++ a
  short : ∀r : Fin 15,past q (t+r.val)=past pulse r.val ++ a

theorem Rotation.all {q a : Trace} {t : Nat} (h : Rotation q t a) (d : Nat) :
    past q (t+d)=past pulse d ++ a := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases l:d<15
    · exact h.short ⟨d,l⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 15≤d by omega)
    rw [show t+(15+k)=t+k+15 by omega,show 15+k=k+15 by omega,add15,ih k (by omega),
      add15,List.append_assoc,List.append_assoc,h.closed]

variable {x s : Tape} {i n : Nat} {r : D} {b : Bool}

theorem Rotation.shift {d t : Nat} {m a q : Trace}
    (p : Rotation q t a) (h : Primed x n q (t+d) m) :
    Primed (steps x t) n pulse d m ∧ trace (steps x t) n t=a := by
  have z := h.train
  rw [p.all,steps_add,Nat.add_comm t d,Profile.join,reverse_cancel] at z
  have length (y : Tape) (u : Nat) : (trace y n u).length=u := by
    induction u generalizing y with
    | zero => rfl
    | succ u ih => rw [trace,List.length_cons,ih]
  have e := List.append_inj z ((length _ _).trans (past_len (p:=pulse) rfl d).symm)
  have u : At (steps x t) n (a.take 4 ++ a.drop 4) := by
    rw [List.take_append_drop,At,p.len];exact e.2
  have inc := (At.take u).1
  rw [At,List.length_take,p.len,Nat.min_eq_left p.recent,p.first] at inc
  refine ⟨⟨rfl,inc,e.1,?_⟩,e.2⟩
  rw [←steps_add];exact h.mark

def slot (s : Tape) := Rec.concat word.testBit 12 (Repeat.unscan (pulse.take 12) s)

theorem full (hn : 2≤n) (h : Ready x n i r b) (w : Window x n 12 word.testBit) :
    Primed x (n+12) later (delay i r+gain r) (lead (prev r) (beat r b)) := by
  have m : delay i r % 15=phase r := by
    have l : ∀r, phase r<15 := by decide +kernel
    have := l r
    unfold delay;omega
  exact Primed.move (path r b) hn (by rw [m];exact table _ _) h w

theorem arithmetic (l : 0<5*i+r.val) :
    delay i r + gain r = 12+delay (i-(r==0).toNat) (prev r) := by
  have e : ∀r : D, phase r + gain r +15*(r==0).toNat = 12+phase (prev r) := by decide +kernel
  have z : (r==0).toNat≤i := by
    by_cases a:r=0
    · subst r; simp at l ⊢; omega
    · rw [show (r==0)=false from beq_eq_false_iff_ne.mpr a];exact Nat.zero_le _
  unfold delay
  have := e r
  omega

theorem rotate : Rotation later 12 (pulse.take 12) := by
  constructor <;> decide +kernel

theorem down (hn : 2≤n) (h : Ready x n i r b) (d : drop x n=slot s)
    (l : 0<5*i+r.val) :
    Ready (steps x 12) (n+12) (i-(r==0).toNat) (prev r) (beat r b) ∧
    drop (steps x 12) (n+12)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  have f := full hn h w
  rw [arithmetic l] at f
  obtain ⟨a,p⟩ := rotate.shift f
  exact ⟨a,by rw [Repeat.before,p,e,Repeat.packed]⟩

end Rule30.LampStop.Quint.Digit
