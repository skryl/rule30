import Rule30.TagRelayApexBobbinDistaffRead
import Rule30.TagRelayApexStampCone

/-! An exact stationary alarm with no clock input. Both histories use
one and the same 8263-cell horizontal word. The alternative detector
needs 21 samples of the column at site −884. -/
namespace Rule30.TagRelay.Apex.Bobbin.Distaff
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open ForwardLoom.Bobbin.Fifo (phase)
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin (source)
open Sequence (size eval lay)
open Beacon (Seen Fits)
set_option Elab.async false
set_option maxHeartbeats 4000000

def quiet : List Command → Nibble → Bool
  | [],_ => true
  | c::cs,i => decide (i≠5) && quiet cs (c.state i)

private theorem combine (u v : List Command) (i : Nibble) :
    quiet (u++v) i=(quiet u i && quiet v (eval u i)) := by
  induction u generalizing i with
  | nil => simp [quiet,eval]
  | cons c cs ih => simp only [List.cons_append,quiet,ih,eval,Bool.and_assoc]

private theorem clean {cs : List Command} {i : Nibble} (a : quiet cs i=true) (t : Nat) :
    Seen cs i t ↔ t=size cs+2109 ∧ eval cs i=5 := by
  constructor
  · rintro ⟨u,v,rfl,rfl,e⟩
    cases v with
    | nil => simp [e]
    | cons c cs =>
      rw [combine,e,quiet] at a
      simp at a
  rintro ⟨rfl,e⟩
  exact ⟨cs,[],(List.append_nil _).symm,rfl,e⟩

private theorem safe (m : Nat) (i : Nibble) (l : i≠5) : quiet (bands m) i=true := by
  induction m generalizing i with
  | zero => rfl
  | succ n ih =>
    have z {j : Nibble} (h : j≠5) : (command 10).state j≠5 :=
      (by decide +kernel : ∀q : Nibble,q≠5 → turn 10 q≠5) j h
    rw [bands,quiet,quiet,quiet,ih _ (z (z (z l)))]
    simp only [decide_eq_true l,decide_eq_true (z l),decide_eq_true (z (z l)),Bool.and_true]

variable {r s : Nat} {b : Bool} {x : Row}

theorem suffix (h : Valid r s b) (e : Bool) :
    quiet (post s) (relay b e)=true ∧ eval (post s) (relay b e)=final (sent b e) 5 := by
  have a := transfer b e
  have p : cell (some (sent b e)) (phase r)≠5 :=
    (by decide +kernel : ∀c : Bool,∀q : Fin 5,cell (some c) q≠5) _ _
  have u : quiet (flush 5) (cell (some (sent b e)) 0)=true :=
    (by decide +kernel : ∀c : Bool,quiet (flush 5) (cell (some c) 0)=true) _
  rw [post,quiet,quiet,eval,eval,combine,Sequence.eval_append]
  change (decide (relay b e≠5) && (decide (turn 4 (relay b e)≠5) &&
    (quiet (bands s) (turn 4 (turn 4 (relay b e))) &&
    quiet (flush 5) (eval (bands s) (turn 4 (turn 4 (relay b e)))))))=true ∧
    eval (flush 5) (eval (bands s) (turn 4 (turn 4 (relay b e))))=_
  rw [a.2.2,←h.1,safe _ _ p,transit,h.2,u,decide_eq_true a.1,decide_eq_true a.2.1]
  exact ⟨rfl,rfl⟩

theorem idle (h : Valid r s b) :
    quiet (plan r s) 3=true ∧ eval (plan r s) 3=final b 5 := by
  rw [plan,Selvedge.Flip.plan,combine,Sequence.eval_append,safe _ _ (by decide),
    enter,h.1,quiet,eval]
  have z : cell none (digit b)≠5 := (by decide +kernel : ∀c : Bool,cell none (digit c)≠5) b
  rw [decide_eq_true z,Bool.true_and,Bool.true_and]
  exact suffix h false

private theorem accepts (r s : Nat) : ∀c,c∈plan r s → Fits true c := by
  have z (k : Nat) : ∀c,c∈bands k → Fits true c := by
    induction k with
    | zero => simp [bands]
    | succ k ih =>
      intro c l
      simp only [bands,List.mem_cons] at l
      rcases l with rfl|rfl|rfl|l
      all_goals first | exact Beacon.basic (by decide) | exact ih c l
  intro c l
  simp only [plan,Selvedge.Flip.plan,post,List.mem_append,List.mem_cons,flush,
    List.mem_replicate] at l
  rcases l with l|rfl|rfl|rfl|l|⟨_,rfl⟩
  all_goals first | exact Beacon.basic (by decide) | exact z r c l | exact z s c l

theorem seen (h : Valid r s b) (t : Nat) :
    Seen (plan r s) 3 t ↔ t=finish r s+2109 ∧ b=true := by
  rw [clean (idle h).1,duration,(idle h).2]
  exact and_congr_right fun _ => by
    have a := (lastFive b 5).2
    change final b 5=5 ↔ b=true ∧ 5=5 at a
    simpa using a

theorem detects (g : Prepared x r s) (h : Valid r s b) (e dense : Bool) (t : Nat) :
    Selvedge.Flip.test dense (path x r e) t ↔ t=finish r s+2109 ∧ sent b e=true := by
  cases e with
  | false =>
    rw [show path x r false=run x by funext j;rw [path,if_neg (by decide)],
      show sent b false=b by rfl]
    change Beacon.found true dense x t ↔ _ ∧ b=true
    exact (Beacon.installed g (accepts _ _) _ _).trans (seen h t)
  | true =>
    rw [show path x r true=Selvedge.Flip.trial x (bands r) 6 by funext j;rw [path,if_pos rfl]]
    rw [Selvedge.Flip.detected (pre:=bands r) (k:=6) (post:=post s) g (accepts _ _),
      boundary]
    split
    · rw [show Selvedge.Flip.plan (bands r) 6 (post s)=plan r s by rfl,seen h]
      unfold finish exitDate at *
      omega
    rw [Selvedge.Flip.changed,enter,h.1]
    rw [show HiddenTile.Holly.Home.Sixteen.phase (Apex.Flip.alternate (cell none (digit b))) 6=relay b true by rfl]
    rw [clean (suffix h true).1,(suffix h true).2]
    have a := (lastFive (sent b true) 5).2
    change final (sent b true) 5=5 ↔ sent b true=true ∧ 5=5 at a
    have v := duration r s
    rw [plan,Selvedge.Flip.plan,Sequence.size_append,size,cost] at v
    change 52656*r+(17208+size (post s))=_ at v
    rw [a]
    unfold exitDate at *
    constructor
    · rintro ⟨u,z,_⟩
      exact ⟨by omega,z⟩
    rintro ⟨u,z⟩
    exact ⟨by omega,z,rfl⟩

def detector := Stamp.marker 8234

theorem extent : detector.start= -8234 ∧ detector.pattern.length=8263 := by
  refine ⟨rfl,?_⟩
  unfold detector Stamp.marker
  rw [List.length_ofFn]

theorem finalMark (g : Prepared x r s) (h : Valid r s b) {e : Bool} (d : sent b e=true) :
    detector.fires (path x r e (finish r s)) := by
  have a := closed g h e
  have z : final (sent b e) 5=5 := (lastFive (sent b e) 5).2.mpr ⟨d,rfl⟩
  rw [z] at a
  let k := Selvedge.adjust (plan r s)
  exact Stamp.present (r:=reader) (n:=1292+7*k) (y:=supply (carry k Fixed.lower)) a
    (by omega)

theorem exact (g : Prepared x r s) (h : Valid r s b) (e : Bool) (t : Nat) :
    detector.fires (path x r e t) ↔ t=finish r s ∧ sent b e=true := by
  constructor
  · intro d
    by_cases l : t<editDate r
    · rw [before _ _ _ l] at d
      have z : Beacon.found true true x (t+2109) := by
        intro j a _
        rw [Nat.add_assoc,run_add]
        exact Stamp.forces d (by change j<5242 at a;omega)
      have v := (seen h _).mp ((Beacon.installed g (accepts _ _) _ _).mp z)
      unfold editDate finish at *
      omega
    have z : Selvedge.Flip.test true (path x r e) (t+2109) := by
      intro j a _
      rw [Nat.add_assoc,continueFrom _ _ _ (Nat.le_of_not_lt l)]
      exact Stamp.forces d (by change j<5242 at a;omega)
    have u := (detects g h e true _).mp z
    exact ⟨by omega,u.2⟩
  rintro ⟨rfl,d⟩
  exact finalMark g h d

theorem halts (h : Valid r s b) :
    detector.eventually (encoding.row (input r s)) ↔ ∃t,line source (input r s) t=[] := by
  rw [halt h]
  have a (t : Nat) :
      detector.fires (run (encoding.row (input r s)) t) ↔ t=finish r s ∧ b=true :=
    exact (encoded r s) h false t
  constructor
  · rintro ⟨t,z⟩
    exact ((a t).mp z).2
  exact fun e => ⟨_,(a _).mpr ⟨rfl,e⟩⟩

end Rule30.TagRelay.Apex.Bobbin.Distaff
