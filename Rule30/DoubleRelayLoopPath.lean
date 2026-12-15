import Rule30.DoubleRelayLoopRead

/-!
Every legal non-comparison stage occurs exactly at its prescribed
remaining physical height. In particular each amount 1 through D
reaches the same shared DECJZ X instruction.
-/
namespace Rule30.Two.Loop
open Recurrent
open Choice (board center)
open Choice.Index (tag)
open Ferry (Matches Valid)

def phase (x y k : Nat) := Stage.decode (Ferry.job (up x y) (up y x) k)

theorem physical (x y k : Nat) (l : k≤slots x y) :
    Stage.Legal (gap x y) (phase x y k) ∧
    (phase x y k).raw (gap x y)=Ferry.job (up x y) (up y x) k := by
  induction k with
  | zero =>
    have e : phase x y 0=Stage.pair x y := by
      simp [phase,Ferry.job,Stage.decode,inverse]
    rw [e];exact ⟨rfl,by simp [Ferry.job,Stage.raw]⟩
  | succ k ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have v := (Ferry.compiled (up x y) (up y x) false).path k (by unfold slots at l;omega)
    have h := v.1.exactSize
    rw [← q,Stage.raw_size] at h
    have z : 0<(phase x y k).left := by unfold slots at l;omega
    have u := p.step z
    rw [phase,Ferry.job_step _ _ _ (by unfold slots at l;omega),← q,Stage.raw_next p z,
      Stage.recover u]
    exact ⟨u,rfl⟩

theorem pointer (x y k : Nat) (g : Bool) :
    Choice.pointer (up x y) (up y x) g k=Choice.pointer x y g k := by
  simp only [Choice.pointer,low,order]

theorem atPass (x y : Nat) (g : Bool) (k : Nat) (h : k≤slots x y) :
    ∃ r, Ready r (slots x y-k) (gap x y) (phase x y k) (Choice.pointer x y g k) (padding x y) ∧
      Valid (up x y+up y x) k ((phase x y k).raw (gap x y)) ∧
      run (install x y g) (1040*k)=board r (slots x y-k) (padding x y) := by
  obtain ⟨p,q⟩ := physical x y k h
  obtain ⟨a,w⟩ := (Ferry.compiled (up x y) (up y x) g).path k h
  rw [← q,pointer] at a
  exact ⟨_,⟨p,a⟩,by rw [q];exact Ferry.valid _ _ _ h,w⟩

theorem exact (x y : Nat) (g : Bool) {t b : Nat} (ht : t≤1040*slots x y+8)
    (hb : tag (extent x y)+t≤b) :
    current (run (encoding.row (Feedback.input x y g)) t) b=
      (phase x y (t/1040)).checkpoint (Choice.pointer x y g (t/1040)) (t%1040) := by
  let k := t/1040
  let u := t%1040
  have eq : t=1040*k+u := by unfold k u;omega
  have p : k≤slots x y := by unfold k;omega
  have l : u<1040 := by unfold u;omega
  obtain ⟨r,v,w,h⟩ := atPass x y g k p
  have a : Matches (up x y) (up y x) g (1040*k+u) (run (install x y g) t) := by
    rw [← eq];exact fun _ _ => rfl
  rw [launch,observed a l (by omega) (by omega)]
  have e : run (install x y g) t=run (board r (slots x y-k) (padding x y)) u := by
    rw [eq,run_add,h]
  rw [e]
  exact v.located w u (by omega)

def pass (x y : Nat) (a : Stage) := slots x y-a.left

variable {x y b : Nat} {a : Stage}

theorem found (p : Stage.Legal (gap x y) a) (q : ∀ i j, a≠.pair i j) :
    min x y<pass x y a ∧ slots x y-pass x y a=a.left ∧ phase x y (pass x y a)=a := by
  have s : slots x y=min x y+span (gap x y) := upper _ _
  have e := Stage.short p q
  have k : min x y<pass x y a := by unfold pass;omega
  have l : slots x y-pass x y a=a.left := by unfold pass;omega
  refine ⟨k,l,?_⟩
  rw [phase,Ferry.job,low,if_neg (by omega)]
  change Stage.decode (Ferry.Job.send (slots x y-pass x y a) (pass x y a-min x y))=_
  rw [l,show pass x y a-min x y=span (gap x y)-a.left by unfold pass;omega]
  have t : Ferry.Job.send a.left (span (gap x y)-a.left)=a.raw (gap x y) := by
    cases a <;> first | rfl | exact False.elim (q _ _ rfl)
  rw [t,Stage.recover p]

theorem arrive (p : Stage.Legal (gap x y) a) (q : ∀ i j, a≠.pair i j) (g : Bool) :
    ∃ r, Ready r a.left (gap x y) a (decide (y<x)) (padding x y) ∧
      Valid (up x y+up y x) (pass x y a) (a.raw (gap x y)) ∧
      run (install x y g) (1040*pass x y a)=board r a.left (padding x y) := by
  obtain ⟨h,u,e⟩ := found p q
  have w := atPass x y g (pass x y a) (by unfold pass;omega)
  rw [u,e,Choice.pointer,if_neg (by omega)] at w
  exact w

/-- At amount w+1, a shared branch occurs (2(w+1)² passes before
the end). The first is reached via collect, the rest via home. -/
def start (d w : Nat) := if w+1=d then Stage.collect 0 w else Stage.home 0 w

theorem repeated (x y w : Nat) (g : Bool) (h : w<gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let k := slots x y-base (w+1)
    let t := 1040*k+4
    let c := center (base (w+1)) (padding x y)
    let z := run (install x y g) t
    current z b=some (config .branch (decide (y<x)) (w+1) 0) ∧
    z (c+72)=decide (y<x) ∧ z (c+74)=decide (y<x) := by
  let a := start (gap x y) w
  have l : Stage.Legal (gap x y) a := by unfold a start;split <;> rw [Stage.Legal] <;> omega
  have q : ∀ i j, a≠.pair i j := by unfold a start;split <;> simp
  have u : a.left=base (w+1) := by unfold a start;split <;> simp [Stage.left]
  have c : a.at4 (decide (y<x))=some (config .branch (decide (y<x)) (w+1) 0) := by
    unfold a start;split <;> rfl
  obtain ⟨r,v,f,p⟩ := arrive l q g
  have e : pass x y a=slots x y-base (w+1) := by rw [pass,u]
  have m : Matches (up x y) (up y x) g (1040*pass x y a+4)
      (run (install x y g) (1040*pass x y a+4)) := fun _ _ => rfl
  have j := (found l q).2.1
  have k : pass x y a≤slots x y := by unfold pass;omega
  dsimp only
  rw [← e,observed m (by decide) (by omega) (by omega),j,run_add,p,← u]
  exact ⟨(v.located f 4 (by omega)).trans c,v.at4.2,v.at4.1⟩

end Rule30.Two.Loop
