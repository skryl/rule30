import Rule30.CanalBallotRepairRead

/-! Any number of consecutive complete repairs may precede the test
of interest. The two choices at the final station are independent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
open Meter.Thirteen (FirstAt)
set_option Elab.async false

def series (u v : Bool) : List Bool → Row → Int → Nat → Row
  | [],x,d,t => path x d u v t
  | p::l,x,d,t =>
    if t<258 then path x d p p t
    else series u v l (path x d p p 258) (d-82) (t-258)

theorem tail (u v p : Bool) (l : List Bool) (x : Row) (d : Int) (t : Nat) :
    series u v (p::l) x d (258+t)=series u v l (path x d p p 258) (d-82) t := by
  rw [series,if_neg (by omega),Nat.add_sub_cancel_left]

theorem ordinary (n : Nat) (x : Row) (d : Int) :
    series false false (List.replicate n false) x d=run x := by
  induction n generalizing x d with
  | zero => exact genuine x d
  | succ n ih =>
    funext t
    rw [List.replicate_succ,series,genuine,ih,←run_add]
    split
    · rfl
    rw [show 258+(t-258)=t by omega]

variable {x : Row} {d : Int} {u v : Bool} {l : List Bool} {n : Nat}

theorem Ready.tapes (h : Ready x d) (u v : Bool) (a : n≤l.length) :
    Show (series u v l x d) (d-82*↑n) (258*n) (l[n]?.getD u) (l[n]?.getD v) := by
  induction l generalizing x d n with
  | nil =>
    have z : n=0 := by simp at a;exact a
    subst n
    simpa [series] using h.show u v
  | cons p l ih =>
    cases n with
    | zero =>
      simp only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,List.getElem?_cons_zero,
        Option.getD]
      exact h.show p p
    | succ n =>
      have j := ih (h.repeat p).2 (n:=n) (by simpa using a)
      unfold Show
      rw [show 258*(n+1)=258+258*n by omega,Nat.add_assoc,Nat.add_assoc,tail,tail,tail,
        show d-82*↑(n+1:Nat)=d-82-82*↑n by omega]
      exact j

theorem Ready.resume (h : Ready x d) (u v : Bool) (l : List Bool) :
    ∃z, Ready z (d-82*↑l.length) ∧
      Screen.Clear (series u v l x d) 0 (258*l.length) (d-82*↑l.length) ∧
      ∀i,series u v l x d (258*l.length+i)=path z (d-82*↑l.length) u v i := by
  induction l generalizing x d with
  | nil =>
    simp only [List.length_nil,Int.natCast_zero,Int.mul_zero,Int.sub_zero,
      Nat.mul_zero,Nat.zero_add]
    exact ⟨x,h,fun _ a => by omega,fun i => rfl⟩
  | cons p l ih =>
    obtain ⟨a,b⟩ := h.repeat p
    obtain ⟨z,r,m,q⟩ := ih b
    rw [List.length_cons,show d-82*↑(l.length+1:Nat)=d-82-82*↑l.length by omega,
      show 258*(l.length+1)=258+258*l.length by omega]
    refine ⟨z,r,?_,fun i => by rw [Nat.add_assoc,tail,q]⟩
    intro i f k
    rw [Nat.zero_add]
    by_cases g : i<258
    · rw [series,if_pos g]
      have y := a i g (2*l.length+k)
      rw [Nat.zero_add,show d-82-41*↑(2*l.length+k:Nat)=d-82-82*↑l.length-41*↑k
        by omega] at y
      exact y
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
    rw [tail]
    simpa only [Nat.zero_add] using m j (by omega) k

theorem Ready.negative (h : Ready x d) (u : Bool) (l : List Bool) (k t : Nat) :
    ¬hit (series u (!u) l x d t) (d-82*↑l.length-41*↑k) := by
  obtain ⟨z,r,m,q⟩ := h.resume u (!u) l
  by_cases a : t<258*l.length
  · simpa only [Nat.zero_add] using m t a k
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [q]
  exact r.stop u k i

theorem Ready.positive (h : Ready x d) (u : Bool) (l : List Bool) (k : Nat) :
    let y := series u u l x d
    let s := d-82*↑l.length-41*↑k
    let t := 258*l.length+96+129*k
    FirstAt (fun i => hit (y i) s) t ∧ Pulse (y t) s ∧ ∀i,y (t+i)=run (y t) i := by
  obtain ⟨z,r,m,q⟩ := h.resume u u l
  obtain ⟨a,b⟩ := r.emit u
  obtain ⟨⟨_,g⟩,j⟩ := b.pulse.arrival k
  have atStep (i : Nat) :
      series u u l x d (258*l.length+96+i)=run (path z (d-82*↑l.length) u u 96) i := by
    rw [Nat.add_assoc,q,later]
  dsimp only [FirstAt]
  rw [atStep]
  refine ⟨⟨j.now,?_⟩,j,fun i => by rw [Nat.add_assoc,atStep,run_add]⟩
  intro i c
  by_cases y : i<258*l.length
  · simpa only [Nat.zero_add] using m i y k
  by_cases w : i<258*l.length+96
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt y)
    rw [q]
    simpa only [Nat.zero_add] using a v (by omega) k
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt w)
  rw [atStep]
  exact g _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
