import Rule30.SparseTagSchedule

/-!
All late contacts are ruled out by an actual pinned bit.
An early run of 128 zeros certifies passage beyond the guard
packets. Both tests concern only the passive reader.
-/
namespace Rule30.SparseTag.Shared

open HiddenTile.Curtain (Query detector)
open HiddenTile

def Loaded (w : Bits) (x : Row) := Curtain.State (plan w) x

variable {w : Bits} {x : Row} {t q : Nat}

theorem Loaded.ready (h : Loaded w x) :
    Curtain.Ready x w.length (payload w) (Curtain.width (plan w).tail)
      (Curtain.chain (plan w).tail) :=
  Curtain.ready (a:=⟨payload w,w.length⟩) (rs:=(plan w).tail) h

theorem Loaded.correct (h : Loaded w x) :
    Reaches (startAt w) ↔ detector.eventually x := by
  rw [answer,←Curtain.source]
  exact Curtain.machine.correct h

theorem Loaded.first (h : Loaded w x) (a : Reaches (startAt w)) :
    ∃ t, Curtain.firstAt x t ∧ 6144*band w.length≤t ∧ t<length w := by
  obtain ⟨s,f⟩ := Curtain.firstExists (h.correct.mp a)
  have g := (Curtain.reading (plan w) h s).mp f
  refine ⟨s,f,?_,Curtain.deadline (plan w) g⟩
  rw [plan,Curtain.report] at g
  have b := budget w.length
  split at g
  · rw [←Option.some.inj g,Curtain.arrival,width]
    unfold Curtain.budget
    omega

  dsimp only at g
  cases e : Curtain.report (Curtain.questions (tail w)) with
  | none => rw [e] at g;cases g
  | some u =>
    rw [e,Option.map] at g
    rw [←Option.some.inj g,width]
    unfold Curtain.time Curtain.budget
    omega

theorem terminal (rs : List Query) (s : Curtain.State rs x)
    (h : ¬detector.eventually x) :
    Curtain.State [] (run x (Curtain.duration rs)) := by
  induction rs generalizing x with
  | nil => exact s
  | cons a rs ih =>
    have o := Curtain.ready s
    have f : a.threshold≤a.word.count true :=
      Nat.le_of_not_gt fun l => h ⟨_,o.high.hit l⟩
    rw [Curtain.duration,run_add]
    apply ih (o.restart f)
    rintro ⟨u,g⟩
    exact h ⟨_+u,by rw [run_add];exact g⟩


theorem Loaded.pin (h : Loaded w x) (a : ¬Reaches (startAt w)) :
    Plan.Pinned.Held (run x (length w)) (-6) := by
  have f := terminal (plan w) h (fun g => a (h.correct.mpr g))
  intro t
  exact (Curtain.idle f t (-6) (by rw [Curtain.width];decide)).trans rfl


theorem Loaded.late (h : Loaded w x) (a : ¬Reaches (startAt w))
    (z : Preview.Blank (run x t) q) :
    t<length w+9*(q+4) := by
  apply Nat.lt_of_not_ge
  intro b
  let n := q/2+3
  have u := Plan.Pinned.spread (h.pin a) (n+1) (t-(length w+9*(n+1)))
  rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by unfold n;omega)] at u
  have j : -6+2*((n+1:Nat):Int)=↑q+↑(2-q%2:Nat) := by unfold n;omega
  rw [j,z _ (by omega)] at u
  contradiction


theorem Loaded.early (h : Loaded w x) (l : t≤6144*band w.length)
    (z : Preview.Blank (run x t) q) : band w.length≤q := by
  apply Nat.le_of_not_gt
  intro b
  obtain ⟨y,p,e⟩ := h.ready.high
  have a := budget w.length
  have d := width w
  have f := (Curtain.layout w.length (payload w)).2
  rw [Curtain.pieces,Curtain.line,Curtain.part,List.append_assoc] at p f
  have g := Curtain.padded (payload w).length
  have u : t<Pace.ticks (Curtain.padding (payload w).length) := by
    rw [g.2.1]
    unfold Curtain.budget;omega
  obtain ⟨j,r,v,c,i,s,_⟩ := p.hot.slice t u
  rw [Pace.width_append] at f
  have thick := Preview.filled c (↑q-↑t) (by
    rw [Pace.width_append]
    unfold Curtain.port Curtain.time Curtain.budget at *
    omega) (by
    unfold Curtain.entry Curtain.top Curtain.size Curtain.budget at *
    omega)

  obtain ⟨m,rM,k⟩ := thick
  rw [←Ruler.same e t _ (by unfold Curtain.port Curtain.time Curtain.budget;omega),
    Ruler.frame,show (↑q:Int)-↑t+↑m+↑t=↑q+↑m by omega,z _ rM] at k
  exact Bool.false_ne_true k

end Rule30.SparseTag.Shared
