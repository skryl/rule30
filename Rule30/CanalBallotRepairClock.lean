import Rule30.CanalBallotRepairRaw

/-! A stationary continuation signal. Test any one of the available
rounds, with the same output time for all successful repairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

variable {x : Row} {d i : Int} {t n : Nat} {u v : Bool} {l : List Bool}

theorem pathStep (x : Row) (d : Int) (u v : Bool) (t : Nat) (e : i≤d) :
    path x d u v (t+1) i=Rule30.step (path x d u v t) i := by
  by_cases a : t<19
  · rw [path,if_pos (by omega),path,if_pos (by omega),run]
  by_cases b : t=19
  · subst t
    change Gate.switch (run (firstRow x d u) 20) (d+19) v i=run (firstRow x d u) 20 i
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 20≤t by omega)
  rw [Nat.add_assoc,after,after,run]

theorem initial (x : Row) (d : Int) (u v : Bool) (l : List Bool) (e : i≤d) :
    series u v l x d 0 i=x i := by
  have a (b c : Bool) : path x d b c 0 i=x i := by
    change Gate.switch x (d+26) b i=_
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  cases l
  · exact a u v
  · rename_i p l;exact a p p

theorem seriesStep (x : Row) (d : Int) (u v : Bool) (l : List Bool) (t : Nat)
    (e : i≤d-82*↑l.length) :
    series u v l x d (t+1) i=Rule30.step (series u v l x d t) i := by
  induction l generalizing x d t with
  | nil => exact pathStep x d u v t (by simpa using e)
  | cons p l ih =>
    rw [List.length_cons] at e
    by_cases a : t<257
    · rw [series,if_pos (by omega),series,if_pos (by omega)]
      exact pathStep x d p p t (by omega)
    by_cases b : t=257
    · subst t
      rw [series,if_neg (by decide),series,if_pos (by decide)]
      change series u v l (path x d p p 258) (d-82) 0 i=_
      rw [initial _ _ _ _ _ (by omega)]
      exact pathStep _ _ _ _ 257 (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 258≤t by omega)
    rw [Nat.add_assoc,tail,tail]
    exact ih _ _ _ (by omega)

theorem trialStep (x : Row) (d : Int) (u v : Bool) (l : List Bool) (t : Nat)
    (e : i≤d-164-82*↑l.length) :
    trial x d l u v (t+1) i=Rule30.step (trial x d l u v t) i := by
  by_cases a : t<640
  · rw [trial,if_pos (by omega),trial,if_pos (by omega),run]
  by_cases b : t=640
  · subst t
    rw [trial,if_neg (by decide),trial,if_pos (by decide)]
    change series u v l (run x 641) (d-164) 0 i=run x 641 i
    exact initial _ _ _ _ _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 641≤t by omega)
  rw [Nat.add_assoc,inside,inside]
  exact seriesStep _ _ _ _ _ _ e

theorem Seed.clock (h : Seed x (post n) false) (a : 4+2*l.length≤13*n)
    (b : ∀i<t,¬hit (trial x (post n) l u v i) 0) :
    Lower (trial x (post n) l u v t) 0 (11+t) := by
  induction t with
  | zero =>
    intro j
    rw [trial,if_pos (by decide),run,h _ (by unfold post;omega),Gate.board,
      if_neg (by unfold post;omega),if_neg (by unfold post;omega),Poll.align,Poll.seaLower]
  | succ t ih =>
    have p := (ih (fun k g => b k (by omega))).next (b t (by omega))
    intro j
    rw [trialStep _ _ _ _ _ _ (by unfold post;omega),←Nat.add_assoc]
    exact p j

theorem Seed.detect (h : Seed x (post n) false) (u : Bool) (a : 4+2*l.length≤13*n) :
    Cycle.Miss (trial x (post n) l u u) (229+1677*n) := by
  obtain ⟨p,b,q⟩ := h.arrival u l (13*n-(4+2*l.length))
  rw [show post n-164-82*↑l.length-41*↑(13*n-(4+2*l.length):Nat)=0
      by unfold post;omega] at p b
  rw [show 737+258*l.length+129*(13*n-(4+2*l.length))=Cycle.date (16+129*n)+5
      by unfold Cycle.date;omega] at p b q
  have r := Cycle.fromZero (j:=16+129*n) (y:=trial x (post n) l u u)
    (fun i g => h.clock a (t:=i) (fun j e => p.2 j (by omega)) 3) ⟨b.1,b.now.2⟩ q
  rw [show 229+1677*n=Cycle.date (16+129*n)+13 by unfold Cycle.date;omega]
  exact r.2.2.2

theorem Seed.veto (h : Seed x (post n) false) (u : Bool) (a : 4+2*l.length≤13*n)
    (t : Nat) : ¬Cycle.alarm (trial x (post n) l u (!u)) t := by
  apply Cycle.dormant
  intro i _
  have r := h.silent u l (13*n-(4+2*l.length))
  rw [show post n-164-82*↑l.length-41*↑(13*n-(4+2*l.length):Nat)=0
    by unfold post;omega] at r
  exact h.clock a (t:=i) (fun j _ => r j) 3

theorem receiver (h : Seed x (post n) false) (u v : Bool) (a : 4+2*l.length≤13*n) :
    let y := trial x (post n) l u v
    ((∃t,Cycle.alarm y t) ↔ ∀k,¬Empty y (post n) k) ∧
    (u=v → Cycle.Miss y (229+1677*n)) ∧
    (u≠v → FirstAt (Empty y (post n)) (11+3*l.length)) := by
  by_cases e : u=v
  · subst v
    have r := h.detect u a
    exact ⟨iff_of_true ⟨_,r.2.2.2.1⟩ (fun _ => h.before _ _ _ (.inr rfl)),
      fun _ => r,fun z => False.elim (z rfl)⟩
  rw [show v=(!u) by cases u <;> cases v <;> first | rfl | contradiction]
  exact ⟨iff_of_false (fun ⟨t,q⟩ => h.veto u a t q) (fun g => g _ (h.empty u l).1),
    fun g => False.elim (by cases u <;> contradiction),fun _ => h.empty u l⟩

theorem acknowledgment {p : Bool} (h : Seed x (post n) p) (a : 0<n) :
    ((∃t,Cycle.alarm (run x) t) ↔ ¬Cycle.halt (p,true)) ∧
    (¬Cycle.halt (p,true) → Cycle.Miss (run x) (229+1677*n)) := by
  rw [Cycle.outcome]
  cases p
  · have g := h.detect false (l:=List.replicate 0 false)
      (by rw [List.length_replicate];omega)
    rw [original] at g
    exact ⟨iff_of_true ⟨_,g.2.2.2.1⟩ (by decide),fun _ => g⟩
  have q (t : Nat) : ¬hit (Gate.path x (post n) false false t) 0 := by
    rw [Gate.genuine,show (0:Int)=post n-41*↑(13*n:Nat) by unfold post;omega]
    exact h.quiet _ _
  have r (i : Nat) := h.input.clock (t:=i) (fun j _ => q j)
  simp only [Gate.genuine] at r
  exact ⟨iff_of_false (fun ⟨t,g⟩ => Cycle.dormant (fun i _ => r i 3) g) (by decide),
    fun e => False.elim (e rfl)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
